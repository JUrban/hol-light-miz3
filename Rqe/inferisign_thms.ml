let inferisign_lem00 = prove_by_refinement(
  `x1 < x3 ==> x3 < x2 ==> (!x. x1 < x /\ x < x2 ==> P x) ==>
    (!x. x1 < x /\ x < x3 ==> P x) /\
    (!x. (x = x3) ==> P x) /\
    (!x. x3 < x /\ x < x2 ==> P x)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:1:4:inferisign_lem00:0", {miz|parameter x1 x3 x2 be real;
parameter P be real->bool;
(real_lt:real->real->bool) (x1:real) (x3:real)
==> (real_lt:real->real->bool) (x3:real) (x2:real)
==> (!(x:real).
         (real_lt:real->real->bool) (x1:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (x2:real)
         ==> (P:real->bool) (x:real))
==> (!(x:real).
         (real_lt:real->real->bool) (x1:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (x3:real)
         ==> (P:real->bool) (x:real)) /\
    (!(x:real). (x:real) = (x3:real) ==> (P:real->bool) (x:real)) /\
    (!(x:real).
         (real_lt:real->real->bool) (x3:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (x2:real)
         ==> (P:real->bool) (x:real)) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) (x:real) (x3:real)
      ==> (real_lt:real->real->bool) (x1:real) (x:real)
      ==> (!(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real))
      ==> (real_lt:real->real->bool) (x3:real) (x2:real)
      ==> (real_lt:real->real->bool) (x1:real) (x3:real)
      ==> (P:real->bool) (x:real) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) (x:real) (x3:real) [3];
    assume (real_lt:real->real->bool) (x1:real) (x:real) [4];
    assume !(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real) [5];
    assume (real_lt:real->real->bool) (x3:real) (x2:real) [6];
    assume (real_lt:real->real->bool) (x1:real) (x3:real) [7];
    (real_lt:real->real->bool) (x:real) (x3:real) /\
    (real_lt:real->real->bool) (x3:real) (x2:real) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3;
    ?(y:real).
        (real_lt:real->real->bool) (x:real) (y:real) /\
        (real_lt:real->real->bool) (y:real) (x2:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x3")),7,6,5,4,3,8;
    (real_lt:real->real->bool) (x:real) (x2:real) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),7,6,5,4,3,9;
    (real_lt:real->real->bool) (x1:real) (x:real) /\
    (real_lt:real->real->bool) (x:real) (x2:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,6,5,4,3,11;
  !(x:real).
      (x:real) = (x3:real)
      ==> (!(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real))
      ==> (real_lt:real->real->bool) (x3:real) (x2:real)
      ==> (real_lt:real->real->bool) (x1:real) (x3:real)
      ==> (P:real->bool) (x:real) [12]
  proof
    let x be real;
    assume (x:real) = (x3:real) [13];
    assume !(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real) [14];
    assume (real_lt:real->real->bool) (x3:real) (x2:real) [15];
    assume (real_lt:real->real->bool) (x1:real) (x3:real) [16];
    (real_lt:real->real->bool) (x1:real) (x:real) /\
    (real_lt:real->real->bool) (x:real) (x2:real) [17]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),16,15,14,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),16,15,14,13,17;
  !(x:real).
      (real_lt:real->real->bool) (x:real) (x2:real)
      ==> (real_lt:real->real->bool) (x3:real) (x:real)
      ==> (!(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real))
      ==> (real_lt:real->real->bool) (x3:real) (x2:real)
      ==> (real_lt:real->real->bool) (x1:real) (x3:real)
      ==> (P:real->bool) (x:real) [18]
  proof
    let x be real;
    assume (real_lt:real->real->bool) (x:real) (x2:real) [19];
    assume (real_lt:real->real->bool) (x3:real) (x:real) [20];
    assume !(x:real).
               (real_lt:real->real->bool) (x1:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (x2:real)
               ==> (P:real->bool) (x:real) [21];
    assume (real_lt:real->real->bool) (x3:real) (x2:real) [22];
    assume (real_lt:real->real->bool) (x1:real) (x3:real) [23];
    (real_lt:real->real->bool) (x1:real) (x3:real) /\
    (real_lt:real->real->bool) (x3:real) (x:real) [24]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),23,22,21,20,19;
    ?(y:real).
        (real_lt:real->real->bool) (x1:real) (y:real) /\
        (real_lt:real->real->bool) (y:real) (x:real) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x3")),23,22,21,20,19,24;
    (real_lt:real->real->bool) (x1:real) (x:real) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),23,22,21,20,19,25;
    (real_lt:real->real->bool) (x1:real) (x:real) /\
    (real_lt:real->real->bool) (x:real) (x2:real) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),23,22,21,20,19,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),23,22,21,20,19,27;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,12,18;
|miz}))]);;

(* }}} *)

let neg_neg_neq_thm = prove_by_refinement(
  `!x y p. x < y /\ poly p x < &0 /\ poly p y < &0 /\
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            (!z. x < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:26:4:neg_neg_neq_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (x:real))
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (y:real))
    ((real_of_num:num->real)0) /\
    (!(z:real).
         (real_lt:real->real->bool) (x:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (y:real)
         ==> ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (z:real) =
               (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((real_of_num:num->real)0) [6];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((real_of_num:num->real)0) [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ==> (F:bool) [9]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real) (p:(real)list) (z:real)) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (z:real)
          ==> (real_lt:real->real->bool) (x:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
               ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (z:real) [13];
        assume (real_lt:real->real->bool) (x:real) (x':real) [14];
        (real_lt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real))) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real))) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real))) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ==> (F:bool) [18]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (z:real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [27]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [28]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,24,23,26,28;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real))
          ==> (F:bool) [29]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [30];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (z:real) (x:real)) [31];
            !(x'':real).
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (y:real))
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (y:real)
                ==> (real_lt:real->real->bool) (z:real) (x'':real)
                ==> (F:bool) [32]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real) (z:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [33];
              assume (real_lt:real->real->bool) (x'':real) (y:real) [34];
              assume (real_lt:real->real->bool) (z:real) (x'':real) [35];
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ==> (real_lt:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [36]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33;
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [37]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,36;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0) [38]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-13" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,37;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0)
              ==> (F:bool) [39]
              proof
                assume (real_lt:real->real->bool)
                       ((real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real)))
                       ((real_of_num:num->real)0) [40];
                (real_lt:real->real->bool) (z:real) (y:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real)) [41]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real)) [42]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,41;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real))
                ==> (F:bool) [43]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (y:real)
                         (z:real)) [44];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [45]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34;
                  (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,45;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,46;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [48]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [49];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (y:real)
                           (z:real))
                           ((real_of_num:num->real)0) [50];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                    ==> (F:bool) [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,50,49,51;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [52]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [53];
                    (real_lt:real->real->bool) (x':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x'':real) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53;
                    ?(y:real).
                        (real_lt:real->real->bool) (x':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x'':real) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,54;
                    (real_lt:real->real->bool) (x':real) (x'':real) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,55;
                    (real_lt:real->real->bool) (x':real) (x'':real)
                    ==> (F:bool) [57]
                    proof
                      assume (real_lt:real->real->bool) (x':real)
                             (x'':real) [58];
                      !(x''':real).
                          (poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (x''':real) =
                          (real_of_num:num->real)0
                          ==> (real_lt:real->real->bool) (x''':real)
                              (x'':real)
                          ==> (real_lt:real->real->bool) (x':real)
                              (x''':real)
                          ==> (F:bool) [59]
                      proof
                        let x''' be real;
                        assume (poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                               (x''':real) =
                               (real_of_num:num->real)0 [60];
                        assume (real_lt:real->real->bool) (x''':real)
                               (x'':real) [61];
                        assume (real_lt:real->real->bool) (x':real)
                               (x''':real) [62];
                        (real_lt:real->real->bool) (x:real) (x':real) /\
                        (real_lt:real->real->bool) (x':real)
                        (x''':real) [63]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                        ?(y:real).
                            (real_lt:real->real->bool) (x:real)
                            (y:real) /\
                            (real_lt:real->real->bool) (y:real)
                            (x''':real) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,63;
                        (real_lt:real->real->bool) (x:real) (x''':real) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,64;
                        (real_lt:real->real->bool) (x''':real)
                        (x'':real) /\
                        (real_lt:real->real->bool) (x'':real) (y:real) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                        ?(y':real).
                            (real_lt:real->real->bool) (x''':real)
                            (y':real) /\
                            (real_lt:real->real->bool) (y':real)
                            (y:real) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,66;
                        (real_lt:real->real->bool) (x''':real) (y:real) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,67;
                        (real_lt:real->real->bool) (x:real) (x''':real) /\
                        (real_lt:real->real->bool) (x''':real) (y:real) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,65,68;
                        (real_lt:real->real->bool) (x:real) (x''':real) /\
                        (real_lt:real->real->bool) (x''':real) (y:real)
                        ==> (F:bool) [70]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,69,70;
                      ~(?(x:real).
                            (real_lt:real->real->bool) (x':real)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            (x'':real) /\
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x:real) =
                            (real_of_num:num->real)0) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,59;
                      ((real_lt:real->real->bool) (x':real) (x'':real) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real)) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ((real_of_num:num->real)0)
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x'':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,71;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x':real"; parse_term "x'':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_NEG))),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,72;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x' < x''")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,56,57;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real)) \/
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0)) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,48,52;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,73;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) x'' < &0")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,47,74;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,42,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p y - poly p z < &0")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,38,39;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (y:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,32;
            ((real_lt:real->real->bool) (z:real) (y:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,75;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,31,30,76;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,29;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ==> (F:bool) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,77;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (z - x) * poly (poly_diff p) x'")),8,7,6,5,4,3,10,14,13,12,19,21,78;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < poly p z - poly p x")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x':real).
            (real_lt:real->real->bool) (x:real) (x':real) /\
            (real_lt:real->real->bool) (x':real) (z:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (?(x':real).
                (real_lt:real->real->bool) (x:real) (x':real) /\
                (real_lt:real->real->bool) (x':real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (F:bool) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,79;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,80;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (z:real)) [81]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y <= x)")]),8,7,6,5,4,3,81;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let neg_neg_neq_thm2 = prove_by_refinement(
  `!x y p. x < y ==> poly p x < &0 ==> poly p y < &0 ==>
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            (!z. x < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:96:4:neg_neg_neq_thm2:0", {miz|forall x y p.
    x < y
    ==> poly p x < &0
    ==> poly p y < &0
    ==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
    ==> (forall z. x < z /\ z < y ==> poly p z < &0)
proof
  let x y be real;
  let p be (real)list;
  assume x < y [hyp];
  assume poly p x < &0 [hyp2];
  assume poly p y < &0 [hyp3];
  assume forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0) [hyp4];
  x < y /\
  poly p x < &0 /\
  poly p y < &0 /\
  (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) [sufficient] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4;
qed by MATCH_MP_TAC neg_neg_neq_thm, sufficient;
|miz}))]);;
(* }}} *)

let pos_pos_neq_thm = prove_by_refinement(
  `!x y p. x < y /\ &0 < poly p x /\ &0 < poly p y /\
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            (!z. x < z /\ z < y ==> &0 < poly p z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:108:4:pos_pos_neq_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (x:real)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (y:real)) /\
    (!(z:real).
         (real_lt:real->real->bool) (x:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (y:real)
         ==> ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (z:real) =
               (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (z:real)) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (y:real)) [6];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (x:real)) [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_le:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ((real_of_num:num->real)0)
    ==> (F:bool) [9]
    proof
      assume (real_le:real->real->bool)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
             ((real_of_num:num->real)0) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (z:real)
          ==> (real_lt:real->real->bool) (x:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
               ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (z:real) [13];
        assume (real_lt:real->real->bool) (x:real) (x':real) [14];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ==> (real_le:real->real->bool)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_le:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0)
        ==> (F:bool) [18]
        proof
          assume (real_lt:real->real->bool)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real)))
                 ((real_of_num:num->real)0) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)))
              ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (z:real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [27]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [28]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,24,23,26,28;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real))
          ==> (F:bool) [29]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [30];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (z:real) (x:real)) [31];
            !(x'':real).
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (y:real))
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (y:real)
                ==> (real_lt:real->real->bool) (z:real) (x'':real)
                ==> (F:bool) [32]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real) (z:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [33];
              assume (real_lt:real->real->bool) (x'':real) (y:real) [34];
              assume (real_lt:real->real->bool) (z:real) (x'':real) [35];
              (real_le:real->real->bool)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))) [36]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))) [37]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,36;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real))) [38]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-13" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,37;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ==> (F:bool) [39]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))) [40];
                (real_lt:real->real->bool) (z:real) (y:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real)) [41]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real)) [42]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,41;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real))
                ==> (F:bool) [43]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (y:real)
                         (z:real)) [44];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real))) [45]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real))) [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,45;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,46;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [48]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [49];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (y:real)
                           (z:real))
                           ((real_of_num:num->real)0) [50];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                        ((real_of_num:num->real)0)
                    ==> (F:bool) [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,50,49,51;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (F:bool) [52]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [53];
                    (real_lt:real->real->bool) (x':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x'':real) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53;
                    ?(y:real).
                        (real_lt:real->real->bool) (x':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x'':real) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,54;
                    (real_lt:real->real->bool) (x':real) (x'':real) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,55;
                    (real_lt:real->real->bool) (x':real) (x'':real)
                    ==> (F:bool) [57]
                    proof
                      assume (real_lt:real->real->bool) (x':real)
                             (x'':real) [58];
                      !(x''':real).
                          (poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (x''':real) =
                          (real_of_num:num->real)0
                          ==> (real_lt:real->real->bool) (x''':real)
                              (x'':real)
                          ==> (real_lt:real->real->bool) (x':real)
                              (x''':real)
                          ==> (F:bool) [59]
                      proof
                        let x''' be real;
                        assume (poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                               (x''':real) =
                               (real_of_num:num->real)0 [60];
                        assume (real_lt:real->real->bool) (x''':real)
                               (x'':real) [61];
                        assume (real_lt:real->real->bool) (x':real)
                               (x''':real) [62];
                        (real_lt:real->real->bool) (x:real) (x':real) /\
                        (real_lt:real->real->bool) (x':real)
                        (x''':real) [63]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                        ?(y:real).
                            (real_lt:real->real->bool) (x:real)
                            (y:real) /\
                            (real_lt:real->real->bool) (y:real)
                            (x''':real) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,63;
                        (real_lt:real->real->bool) (x:real) (x''':real) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,64;
                        (real_lt:real->real->bool) (x''':real)
                        (x'':real) /\
                        (real_lt:real->real->bool) (x'':real) (y:real) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                        ?(y':real).
                            (real_lt:real->real->bool) (x''':real)
                            (y':real) /\
                            (real_lt:real->real->bool) (y':real)
                            (y:real) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,66;
                        (real_lt:real->real->bool) (x''':real) (y:real) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,67;
                        (real_lt:real->real->bool) (x:real) (x''':real) /\
                        (real_lt:real->real->bool) (x''':real) (y:real) [69]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,65,68;
                        (real_lt:real->real->bool) (x:real) (x''':real) /\
                        (real_lt:real->real->bool) (x''':real) (y:real)
                        ==> (F:bool) [70]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,62,61,60,69,70;
                      ~(?(x:real).
                            (real_lt:real->real->bool) (x':real)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            (x'':real) /\
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x:real) =
                            (real_of_num:num->real)0) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,59;
                      ((real_lt:real->real->bool) (x':real) (x'':real) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real))
                       ((real_of_num:num->real)0) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x'':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,71;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x':real"; parse_term "x'':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_POS))),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,58,72;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x' < x''")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,53,56,57;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,48,52;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ==> (F:bool) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,73;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (y - z) * poly (poly_diff p) x''")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,44,47,74;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,40,42,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < poly p y - poly p z")),8,7,6,5,4,3,10,14,13,12,19,31,30,35,34,33,38,39;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (y:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,31,30,32;
            ((real_lt:real->real->bool) (z:real) (y:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,31,30,75;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,31,30,76;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real)) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0)) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,29;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,77;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x' < &0")),8,7,6,5,4,3,10,14,13,12,19,21,78;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - poly p x < &0")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x':real).
            (real_lt:real->real->bool) (x:real) (x':real) /\
            (real_lt:real->real->bool) (x':real) (z:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (?(x':real).
                (real_lt:real->real->bool) (x:real) (x':real) /\
                (real_lt:real->real->bool) (x':real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (F:bool) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,79;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,80;
    ~(real_le:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (z:real))
     ((real_of_num:num->real)0) [81]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y <= x)")]),8,7,6,5,4,3,81;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let pos_pos_neq_thm2 = prove_by_refinement(
  `!x y p. x < y ==> poly p x > &0 ==> poly p y > &0 ==>
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            (!z. x < z /\ z < y ==> poly p z > &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:178:4:pos_pos_neq_thm2:0", {miz|forall x y p.
    x < y
    ==> poly p x > &0
    ==> poly p y > &0
    ==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
    ==> (forall z. x < z /\ z < y ==> poly p z > &0)
proof
  forall x y p.
      x < y
      ==> &0 < poly p x
      ==> &0 < poly p y
      ==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
      ==> (forall z. x < z /\ z < y ==> &0 < poly p z) [sufficient]
  proof
    let x y be real;
    let p be (real)list;
    assume x < y [hyp];
    assume &0 < poly p x [hyp2];
    assume &0 < poly p y [hyp3];
    assume forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0) [hyp4];
    x < y /\
    &0 < poly p x /\
    &0 < poly p y /\
    (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) [sufficient2] by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4;
  qed by MATCH_MP_TAC pos_pos_neq_thm, sufficient2;
qed by REWRITE_TAC [real_gt], sufficient;
|miz}))]);;
(* }}} *)

let pos_neg_neq_thm = prove_by_refinement(
  `!x y p. x < y /\ &0 < poly p x /\ poly p y < &0 /\
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            ?X. x < X /\ X < y /\ (poly p X = &0) /\
              (!z. x < z /\ z < X ==> &0 < poly p z) /\
              (!z. X < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:191:4:pos_neg_neq_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (x:real)) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (y:real))
    ((real_of_num:num->real)0) /\
    (!(z:real).
         (real_lt:real->real->bool) (x:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (y:real)
         ==> ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (z:real) =
               (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0))) [1]
proof
  !(x:real) (y:real) (p:(real)list).
      (!(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)
           ==> ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real) =
                 (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0))) [2]
  proof
    let x y be real;
    let p be (real)list;
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [3];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((real_of_num:num->real)0) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (x:real)) [5];
    assume (real_lt:real->real->bool) (x:real) (y:real) [6];
    !(X:real).
        (real_lt:real->real->bool) (x:real) (X:real) /\
        (real_lt:real->real->bool) (X:real) (y:real) /\
        (poly:(real)list->real->real) (p:(real)list) (X:real) =
        (real_of_num:num->real)0
        ==> (?(X:real).
                 (real_lt:real->real->bool) (x:real) (X:real) /\
                 (real_lt:real->real->bool) (X:real) (y:real) /\
                 (poly:(real)list->real->real) (p:(real)list) (X:real) =
                 (real_of_num:num->real)0 /\
                 (!(z:real).
                      (real_lt:real->real->bool) (x:real) (z:real) /\
                      (real_lt:real->real->bool) (z:real) (X:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))) /\
                 (!(z:real).
                      (real_lt:real->real->bool) (X:real) (z:real) /\
                      (real_lt:real->real->bool) (z:real) (y:real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((real_of_num:num->real)0))) [7]
    proof
      let X be real;
      assume (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 [8];
      (poly:(real)list->real->real) (p:(real)list) (X:real) =
      (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) (X:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (X:real)
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0))) [9]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 [10];
        assume (real_lt:real->real->bool) (X:real) (y:real) [11];
        assume (real_lt:real->real->bool) (x:real) (X:real) [12];
        !(z:real).
            (real_lt:real->real->bool) (z:real) (X:real)
            ==> (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) [13]
        proof
          let z be real;
          assume (real_lt:real->real->bool) (z:real) (X:real) [14];
          assume (real_lt:real->real->bool) (x:real) (z:real) [15];
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0)
          ==> (F:bool) [16]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real))
                   ((real_of_num:num->real)0) [17];
            !(N:real).
                (real_lt:real->real->bool) (x:real) (N:real) /\
                (real_lt:real->real->bool) (N:real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [18]
            proof
              let N be real;
              assume (real_lt:real->real->bool) (x:real) (N:real) /\
                     (real_lt:real->real->bool) (N:real) (z:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (z:real) (x:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (N:real)) [19];
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (real_lt:real->real->bool) (N:real) (z:real)
              ==> (real_lt:real->real->bool) (x:real) (N:real)
              ==> (F:bool) [20]
              proof
                assume (real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real)) =
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (N:real)) [21];
                assume (real_lt:real->real->bool) (N:real) (z:real) [22];
                assume (real_lt:real->real->bool) (x:real) (N:real) [23];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (x:real))
                ==> (real_lt:real->real->bool)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (z:real))
                    ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    (x:real)))
                    ((real_of_num:num->real)0) [24]
                  by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21;
                (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    (x:real)))
                    ((real_of_num:num->real)0) [25]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,24;
                (real_lt:real->real->bool)
                ((real_sub:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)))
                ((real_of_num:num->real)0) [26]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,25;
                (real_lt:real->real->bool)
                ((real_sub:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)))
                ((real_of_num:num->real)0)
                ==> (F:bool) [27]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                         ((poly:(real)list->real->real) (p:(real)list)
                         (x:real)))
                         ((real_of_num:num->real)0) [28];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (x:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real)))
                      ((real_of_num:num->real)0) [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ((real_of_num:num->real)0) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),6,5,4,3,12,11,10,15,14,17,23,22,21,28,29;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [31]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real)) [32];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (z:real)
                           (x:real))
                           ((real_of_num:num->real)0) [33];
                    (real_lt:real->real->bool) (x:real) (z:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (x:real)) [34]
                      by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real)) [35]
                      by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,34;
                    (real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (x:real))
                    ==> (F:bool) [36]
                      by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ==> (F:bool) [37]
                      by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,35,37;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real) (z:real) (x:real))
                  ==> (F:bool) [38]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real))
                           ((real_of_num:num->real)0) [39];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_sub:real->real->real) (z:real)
                           (x:real)) [40];
                    !(M:real).
                        (real_lt:real->real->bool) (z:real) (M:real) /\
                        (real_lt:real->real->bool) (M:real) (X:real) /\
                        (real_sub:real->real->real)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (X:real) (z:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (M:real))
                        ==> (F:bool) [41]
                    proof
                      let M be real;
                      assume (real_lt:real->real->bool) (z:real)
                             (M:real) /\
                             (real_lt:real->real->bool) (M:real)
                             (X:real) /\
                             (real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (z:real)) =
                             (real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                             ((poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                             (M:real)) [42];
                      (real_sub:real->real->real)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (X:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (real_lt:real->real->bool) (M:real) (X:real)
                      ==> (real_lt:real->real->bool) (z:real) (M:real)
                      ==> (F:bool) [43]
                      proof
                        assume (real_sub:real->real->real)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (X:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (M:real)) [44];
                        assume (real_lt:real->real->bool) (M:real)
                               (X:real) [45];
                        assume (real_lt:real->real->bool) (z:real)
                               (M:real) [46];
                        (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real))) [47]
                          by MIZ3_HOL_CONTEXT ["Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))) [48]
                          by MIZ3_HOL_BRANCHES ["Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,47;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ==> (F:bool) [49]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_sub:real->real->real)
                                  ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (z:real))) [50];
                          (real_lt:real->real->bool) (z:real) (X:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real)) [51]
                            by MIZ3_HOL_CONTEXT ["Z-19"; "Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (X:real)
                          (z:real)) [52]
                            by MIZ3_HOL_BRANCHES ["Z-19"; "Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,51;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (X:real)
                          (z:real))
                          ==> (F:bool) [53]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_sub:real->real->real)
                                    (X:real)
                                   (z:real)) [54];
                            (real_sub:real->real->real)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)) =
                            (real_mul:real->real->real)
                            ((real_sub:real->real->real) (X:real)
                            (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)0)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real)))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (X:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real))) [55]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (X:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real))) [56]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,55;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))) [57]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,56;
                            (real_lt:real->real->bool)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real) (X:real)
                                (z:real))
                                ((real_of_num:num->real)0)
                            ==> (F:bool) [58]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real))
                                     ((real_of_num:num->real)0) [59];
                              assume (real_lt:real->real->bool)
                                     ((real_sub:real->real->real)
                                      (X:real)
                                     (z:real))
                                     ((real_of_num:num->real)0) [60];
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ==> (real_lt:real->real->bool)
                                  ((real_sub:real->real->real) (X:real)
                                  (z:real))
                                  ((real_of_num:num->real)0)
                              ==> (F:bool) [61]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50;
                              (real_lt:real->real->bool)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((real_of_num:num->real)0)
                              ==> (F:bool) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,61;
                              (F:bool) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,60,62;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM IGNORE),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,60,59,63;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (F:bool) [64]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real)) [65];
                              (real_lt:real->real->bool) (N:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (M:real) [66]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65;
                              ?(y:real).
                                  (real_lt:real->real->bool) (N:real)
                                  (y:real) /\
                                  (real_lt:real->real->bool) (y:real)
                                  (M:real) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,66;
                              (real_lt:real->real->bool) (N:real)
                              (M:real) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,67;
                              (real_lt:real->real->bool) (N:real)
                              (M:real)
                              ==> (F:bool) [69]
                              proof
                                assume (real_lt:real->real->bool)
                                       (N:real)
                                       (M:real) [70];
                                !(K:real).
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (K:real) =
                                    (real_of_num:num->real)0
                                    ==> (F:bool) [71]
                                proof
                                  let K be real;
                                  assume (real_lt:real->real->bool)
                                         (N:real)
                                         (K:real) /\
                                         (real_lt:real->real->bool)
                                         (K:real)
                                         (M:real) /\
                                         (poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (K:real) =
                                         (real_of_num:num->real)0 [72];
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (real_lt:real->real->bool)
                                      (K:real)
                                      (M:real)
                                  ==> (real_lt:real->real->bool)
                                      (N:real)
                                      (K:real)
                                  ==> (F:bool) [73]
                                  proof
                                    assume (poly:(real)list->real->real)
                                           ((poly_diff:(real)list->(real)list)
                                           (p:(real)list))
                                           (K:real) =
                                           (real_of_num:num->real)0 [74];
                                    assume (real_lt:real->real->bool)
                                           (K:real)
                                           (M:real) [75];
                                    assume (real_lt:real->real->bool)
                                           (N:real)
                                           (K:real) [76];
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) /\
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) [77]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (K:real) [78]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,77;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,78;
                                    (real_lt:real->real->bool) (M:real)
                                    (X:real) /\
                                    (real_lt:real->real->bool) (X:real)
                                    (y:real) [80]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (M:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [81]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,80;
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [82]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,81;
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [83]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,82;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (K:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [84]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,83;
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,84;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,79,85;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real)
                                    ==> (F:bool) [87]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < K /\\  K < y")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,86,87;
                                  (real_lt:real->real->bool) (N:real)
                                  (K:real) /\
                                  (real_lt:real->real->bool) (K:real)
                                  (M:real) /\
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (F:bool) [88]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,73;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,72,88;
                                ~(?(x:real).
                                      (real_lt:real->real->bool)
                                      (N:real)
                                      (x:real) /\
                                      (real_lt:real->real->bool)
                                      (x:real)
                                      (M:real) /\
                                      (poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                      (x:real) =
                                      (real_of_num:num->real)0) [89]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "K:real"))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,71;
                                ((real_lt:real->real->bool) (N:real)
                                 (M:real) /\
                                 (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (N:real))
                                 ((real_of_num:num->real)0) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (M:real))
                                 ==> (?(x:real).
                                          (real_lt:real->real->bool)
                                          (N:real)
                                          (x:real) /\
                                          (real_lt:real->real->bool)
                                          (x:real)
                                          (M:real) /\
                                          (poly:(real)list->real->real)
                                          ((poly_diff:(real)list->(real)list)
                                          (p:(real)list))
                                          (x:real) =
                                          (real_of_num:num->real)0))
                                ==> (F:bool) [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,89;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "N:real"; parse_term "M:real"]
     (REWRITE_RULE [real_gt] POLY_IVT_POS))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,90;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N < M")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,68,69;
                            ~((real_lt:real->real->bool)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((real_of_num:num->real)0) /\
                              (real_lt:real->real->bool)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))
                              ((real_of_num:num->real)0) \/
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real)) /\
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,58,64;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ==> (F:bool) [92]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT]),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,91;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (X - z) * poly (poly_diff p) M")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,57,92;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < X - z")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,52,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < &0 - poly p z")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,48,49;
                      (real_lt:real->real->bool) (z:real) (M:real) /\
                      (real_lt:real->real->bool) (M:real) (X:real) /\
                      (real_sub:real->real->real)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (X:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (F:bool) [93]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,43;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,42,93;
                    ~(?(x:real).
                          (real_lt:real->real->bool) (z:real) (x:real) /\
                          (real_lt:real->real->bool) (x:real) (X:real) /\
                          (real_sub:real->real->real)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (X:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,41;
                    ((real_lt:real->real->bool) (z:real) (X:real)
                     ==> (?(x:real).
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (X:real) /\
                              (real_sub:real->real->real)
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (X:real))
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (z:real)) =
                              (real_mul:real->real->real)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (x:real))))
                    ==> (F:bool) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,94;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "X:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,95;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real)) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real)) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))
                    ((real_of_num:num->real)0)) [96]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,31,38;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),6,5,4,3,12,11,10,15,14,17,23,22,21,28,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) N < &0")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,30,97;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - poly p x < &0")),6,5,4,3,12,11,10,15,14,17,23,22,21,26,27;
              (real_lt:real->real->bool) (x:real) (N:real) /\
              (real_lt:real->real->bool) (N:real) (z:real) /\
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (F:bool) [98]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,19,98;
            ~(?(x':real).
                  (real_lt:real->real->bool) (x:real) (x':real) /\
                  (real_lt:real->real->bool) (x':real) (z:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (x:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x':real))) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:real"))),6,5,4,3,12,11,10,15,14,17,18;
            ((real_lt:real->real->bool) (x:real) (z:real)
             ==> (?(x':real).
                      (real_lt:real->real->bool) (x:real) (x':real) /\
                      (real_lt:real->real->bool) (x':real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real))))
            ==> (F:bool) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,99;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,17,100;
          (real_of_num:num->real)0 =
          (poly:(real)list->real->real) (p:(real)list) (z:real)
          ==> (F:bool) [101]
          proof
            assume (real_of_num:num->real)0 =
                   (poly:(real)list->real->real) (p:(real)list)
                   (z:real) [102];
            (poly:(real)list->real->real) (p:(real)list) (z:real) =
            (real_of_num:num->real)0
            ==> (F:bool) [103]
            proof
              assume (poly:(real)list->real->real) (p:(real)list)
                     (z:real) =
                     (real_of_num:num->real)0 [104];
              !(M:real).
                  (real_lt:real->real->bool) (z:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (X:real) /\
                  ((real_sub:real->real->real) (X:real) (z:real) =
                   (real_of_num:num->real)0 \/
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (M:real) =
                   (real_of_num:num->real)0)
                  ==> (F:bool) [105]
              proof
                let M be real;
                assume (real_lt:real->real->bool) (z:real) (M:real) /\
                       (real_lt:real->real->bool) (M:real) (X:real) /\
                       ((real_sub:real->real->real) (X:real) (z:real) =
                        (real_of_num:num->real)0 \/
                        (poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                        (M:real) =
                        (real_of_num:num->real)0) [106];
                (real_sub:real->real->real) (X:real) (z:real) =
                (real_of_num:num->real)0
                ==> (real_lt:real->real->bool) (M:real) (X:real)
                ==> (real_lt:real->real->bool) (z:real) (M:real)
                ==> (F:bool) [107]
                proof
                  assume (real_sub:real->real->real) (X:real) (z:real) =
                         (real_of_num:num->real)0 [108];
                  assume (real_lt:real->real->bool) (M:real) (X:real) [109];
                  assume (real_lt:real->real->bool) (z:real) (M:real) [110];
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_sub:real->real->real) (X:real) (z:real) =
                      (real_of_num:num->real)0
                  ==> (F:bool) [111]
                    by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,104,110,109;
                  (real_sub:real->real->real) (X:real) (z:real) =
                  (real_of_num:num->real)0
                  ==> (F:bool) [112]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (USE_THEN "Z-4" MP_TAC),6,5,4,3,12,11,10,15,14,104,110,109,111;
                  (F:bool) [113]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,104,110,109,108,112;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,3,12,11,10,15,14,104,110,109,108,113;
                (poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
                (M:real) =
                (real_of_num:num->real)0
                ==> (real_lt:real->real->bool) (M:real) (X:real)
                ==> (real_lt:real->real->bool) (z:real) (M:real)
                ==> (F:bool) [114]
                proof
                  assume (poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                         (M:real) =
                         (real_of_num:num->real)0 [115];
                  assume (real_lt:real->real->bool) (M:real) (X:real) [116];
                  assume (real_lt:real->real->bool) (z:real) (M:real) [117];
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (M:real) [118]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,104,117,116,115;
                  ?(y:real).
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_lt:real->real->bool) (y:real) (M:real) [119]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,15,14,104,117,116,115,118;
                  (real_lt:real->real->bool) (x:real) (M:real) [120]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,104,117,116,115,119;
                  (real_lt:real->real->bool) (M:real) (X:real) /\
                  (real_lt:real->real->bool) (X:real) (y:real) [121]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,104,117,116,115;
                  ?(y':real).
                      (real_lt:real->real->bool) (M:real) (y':real) /\
                      (real_lt:real->real->bool) (y':real) (y:real) [122]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,15,14,104,117,116,115,121;
                  (real_lt:real->real->bool) (M:real) (y:real) [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,104,117,116,115,122;
                  (real_lt:real->real->bool) (x:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (y:real) [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,104,117,116,115,120,123;
                  (real_lt:real->real->bool) (x:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (y:real)
                  ==> (F:bool) [125]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,15,14,104,117,116,115;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < M /\\  M < y")),6,5,4,3,12,11,10,15,14,104,117,116,115,124,125;
                (real_lt:real->real->bool) (z:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (X:real) /\
                ((real_sub:real->real->real) (X:real) (z:real) =
                 (real_of_num:num->real)0 \/
                 (poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (M:real) =
                 (real_of_num:num->real)0)
                ==> (F:bool) [126]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,104,107,114;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,104,106,126;
              ~(?(x:real).
                    (real_lt:real->real->bool) (z:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (X:real) /\
                    ((real_sub:real->real->real) (X:real) (z:real) =
                     (real_of_num:num->real)0 \/
                     (poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (x:real) =
                     (real_of_num:num->real)0)) [127]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,15,14,104,105;
              ~(?(x:real).
                    (real_lt:real->real->bool) (z:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (X:real) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (X:real) (z:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real)) =
                    (real_of_num:num->real)0) [128]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ENTIRE]),6,5,4,3,12,11,10,15,14,104,127;
              ~(?(x:real).
                    (real_lt:real->real->bool) (z:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (X:real) /\
                    (real_of_num:num->real)0 =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (X:real) (z:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))) [129]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x:real = y) <=> (y = x)")]),6,5,4,3,12,11,10,15,14,104,128;
              ~(?(x:real).
                    (real_lt:real->real->bool) (z:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (X:real) /\
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)0)
                    ((real_of_num:num->real)0) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (X:real) (z:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))) [130]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,15,14,104,129;
              ((real_lt:real->real->bool) (z:real) (X:real)
               ==> (?(x:real).
                        (real_lt:real->real->bool) (z:real) (x:real) /\
                        (real_lt:real->real->bool) (x:real) (X:real) /\
                        (real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (X:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (X:real) (z:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real))))
              ==> (F:bool) [131]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,104,130;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "X:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,104,131;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),6,5,4,3,12,11,10,15,14,102,103;
          ~((real_lt:real->real->bool)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0) \/
            (real_of_num:num->real)0 =
            (poly:(real)list->real->real) (p:(real)list) (z:real)) [132]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,16,101;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y < x \\/ (x = y))")]),6,5,4,3,12,11,10,15,14,132;
        !(z:real).
            (real_lt:real->real->bool) (x:real) (z:real) /\
            (real_lt:real->real->bool) (z:real) (X:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) [133]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,13;
        !(z:real).
            (real_lt:real->real->bool) (z:real) (y:real)
            ==> (real_lt:real->real->bool) (X:real) (z:real)
            ==> (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) [134]
        proof
          let z be real;
          assume (real_lt:real->real->bool) (z:real) (y:real) [135];
          assume (real_lt:real->real->bool) (X:real) (z:real) [136];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ==> (F:bool) [137]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real)) [138];
            !(N:real).
                (real_lt:real->real->bool) (X:real) (N:real) /\
                (real_lt:real->real->bool) (N:real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [139]
            proof
              let N be real;
              assume (real_lt:real->real->bool) (X:real) (N:real) /\
                     (real_lt:real->real->bool) (N:real) (z:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                     ((real_of_num:num->real)0) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (z:real) (X:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (N:real)) [140];
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (X:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (real_lt:real->real->bool) (N:real) (z:real)
              ==> (real_lt:real->real->bool) (X:real) (N:real)
              ==> (F:bool) [141]
              proof
                assume (real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                       ((real_of_num:num->real)0) =
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (N:real)) [142];
                assume (real_lt:real->real->bool) (N:real) (z:real) [143];
                assume (real_lt:real->real->bool) (X:real) (N:real) [144];
                (poly:(real)list->real->real) (p:(real)list) (z:real) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [145]
                proof
                  assume (poly:(real)list->real->real) (p:(real)list)
                         (z:real) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real) (z:real)
                         (X:real))
                         ((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                         (N:real)) [146];
                  (poly:(real)list->real->real) (p:(real)list) (z:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real))) [147]
                    by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real))) [148]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,147;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))) [149]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,148;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (z:real) (X:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [150]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real))
                           ((real_of_num:num->real)0) [151];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (z:real)
                           (X:real))
                           ((real_of_num:num->real)0) [152];
                    (real_lt:real->real->bool) (X:real) (z:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (X:real)) [153]
                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,152,151;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real)) [154]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,152,151,153;
                    (real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (X:real))
                    ==> (F:bool) [155]
                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,152,151;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ==> (F:bool) [156]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,152,151,155;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - X")),6,5,4,3,12,11,10,136,135,138,144,143,146,152,151,154,156;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real) (z:real) (X:real))
                  ==> (F:bool) [157]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real)) [158];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_sub:real->real->real) (z:real)
                           (X:real)) [159];
                    !(M:real).
                        (real_lt:real->real->bool) (z:real) (M:real) /\
                        (real_lt:real->real->bool) (M:real) (y:real) /\
                        (real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (M:real))
                        ==> (F:bool) [160]
                    proof
                      let M be real;
                      assume (real_lt:real->real->bool) (z:real)
                             (M:real) /\
                             (real_lt:real->real->bool) (M:real)
                             (y:real) /\
                             (real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (z:real)) =
                             (real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                             ((poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                             (M:real)) [161];
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (real_lt:real->real->bool) (M:real) (y:real)
                      ==> (real_lt:real->real->bool) (z:real) (M:real)
                      ==> (F:bool) [162]
                      proof
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (M:real)) [163];
                        assume (real_lt:real->real->bool) (M:real)
                               (y:real) [164];
                        assume (real_lt:real->real->bool) (z:real)
                               (M:real) [165];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ==> (real_lt:real->real->bool)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                            ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ((real_of_num:num->real)0) [166]
                          by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163;
                        (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ((real_of_num:num->real)0) [167]
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-5" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,166;
                        (real_lt:real->real->bool)
                        ((real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ((real_of_num:num->real)0) [168]
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-12" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,167;
                        (real_lt:real->real->bool)
                        ((real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ((real_of_num:num->real)0)
                        ==> (F:bool) [169]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_sub:real->real->real)
                                  ((poly:(real)list->real->real)
                                   (p:(real)list)
                                  (y:real))
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (z:real)))
                                 ((real_of_num:num->real)0) [170];
                          (real_lt:real->real->bool) (z:real) (y:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real)) [171]
                            by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-18"; "Z-17"; "Z-16"; "Z-15"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real)) [172]
                            by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-18"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-6" MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,171;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ==> (F:bool) [173]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_sub:real->real->real)
                                    (y:real)
                                   (z:real)) [174];
                            (real_sub:real->real->real)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)) =
                            (real_mul:real->real->real)
                            ((real_sub:real->real->real) (y:real)
                            (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (y:real))
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real)))
                                ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (y:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real)))
                                ((real_of_num:num->real)0) [175]
                              by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164;
                            (real_lt:real->real->bool)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (y:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real)))
                                ((real_of_num:num->real)0) [176]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,175;
                            (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ((real_of_num:num->real)0) [177]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,176;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real) (y:real)
                                (z:real))
                                ((real_of_num:num->real)0)
                            ==> (F:bool) [178]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real)) [179];
                              assume (real_lt:real->real->bool)
                                     ((real_sub:real->real->real)
                                      (y:real)
                                     (z:real))
                                     ((real_of_num:num->real)0) [180];
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ==> (real_lt:real->real->bool)
                                  ((real_sub:real->real->real) (y:real)
                                  (z:real))
                                  ((real_of_num:num->real)0)
                              ==> (F:bool) [181]
                                by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170;
                              (real_lt:real->real->bool)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((real_of_num:num->real)0)
                              ==> (F:bool) [182]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,181;
                              (F:bool) [183]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,180,182;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM IGNORE),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,180,179,183;
                            (real_lt:real->real->bool)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ((real_of_num:num->real)0)
                            ==> (F:bool) [184]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real))
                                     ((real_of_num:num->real)0) [185];
                              (real_lt:real->real->bool) (N:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (M:real) [186]
                                by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185;
                              ?(y:real).
                                  (real_lt:real->real->bool) (N:real)
                                  (y:real) /\
                                  (real_lt:real->real->bool) (y:real)
                                  (M:real) [187]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,186;
                              (real_lt:real->real->bool) (N:real)
                              (M:real) [188]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,187;
                              (real_lt:real->real->bool) (N:real)
                              (M:real)
                              ==> (F:bool) [189]
                              proof
                                assume (real_lt:real->real->bool)
                                       (N:real)
                                       (M:real) [190];
                                !(K:real).
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (K:real) =
                                    (real_of_num:num->real)0
                                    ==> (F:bool) [191]
                                proof
                                  let K be real;
                                  assume (real_lt:real->real->bool)
                                         (N:real)
                                         (K:real) /\
                                         (real_lt:real->real->bool)
                                         (K:real)
                                         (M:real) /\
                                         (poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (K:real) =
                                         (real_of_num:num->real)0 [192];
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (real_lt:real->real->bool)
                                      (K:real)
                                      (M:real)
                                  ==> (real_lt:real->real->bool)
                                      (N:real)
                                      (K:real)
                                  ==> (F:bool) [193]
                                  proof
                                    assume (poly:(real)list->real->real)
                                           ((poly_diff:(real)list->(real)list)
                                           (p:(real)list))
                                           (K:real) =
                                           (real_of_num:num->real)0 [194];
                                    assume (real_lt:real->real->bool)
                                           (K:real)
                                           (M:real) [195];
                                    assume (real_lt:real->real->bool)
                                           (N:real)
                                           (K:real) [196];
                                    (real_lt:real->real->bool) (x:real)
                                    (X:real) /\
                                    (real_lt:real->real->bool) (X:real)
                                    (N:real) [197]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (N:real) [198]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,197;
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) [199]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,198;
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) /\
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) [200]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,199;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (K:real) [201]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,200;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) [202]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,201;
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [203]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (K:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [204]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,203;
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [205]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,204;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [206]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,202,205;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real)
                                    ==> (F:bool) [207]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < K /\\  K < y")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,196,195,194,206,207;
                                  (real_lt:real->real->bool) (N:real)
                                  (K:real) /\
                                  (real_lt:real->real->bool) (K:real)
                                  (M:real) /\
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (F:bool) [208]
                                    by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,193;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,192,208;
                                ~(?(x:real).
                                      (real_lt:real->real->bool)
                                      (N:real)
                                      (x:real) /\
                                      (real_lt:real->real->bool)
                                      (x:real)
                                      (M:real) /\
                                      (poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                      (x:real) =
                                      (real_of_num:num->real)0) [209]
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "K:real"))),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,191;
                                ((real_lt:real->real->bool) (N:real)
                                 (M:real) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (N:real)) /\
                                 (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (M:real))
                                 ((real_of_num:num->real)0)
                                 ==> (?(x:real).
                                          (real_lt:real->real->bool)
                                          (N:real)
                                          (x:real) /\
                                          (real_lt:real->real->bool)
                                          (x:real)
                                          (M:real) /\
                                          (poly:(real)list->real->real)
                                          ((poly_diff:(real)list->(real)list)
                                          (p:(real)list))
                                          (x:real) =
                                          (real_of_num:num->real)0))
                                ==> (F:bool) [210]
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,209;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "N:real"; parse_term "M:real"]
     (REWRITE_RULE [real_gt] POLY_IVT_NEG))),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,190,210;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N < M")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,185,188,189;
                            ~((real_lt:real->real->bool)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((real_of_num:num->real)0) /\
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real)) \/
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real)) /\
                              (real_lt:real->real->bool)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))
                              ((real_of_num:num->real)0)) [211]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,178,184;
                            (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ((real_of_num:num->real)0)
                            ==> (F:bool) [212]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,211;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) M < &0")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,174,177,212;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,170,172,173;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "poly p y - poly p z < &0")),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,165,164,163,168,169;
                      (real_lt:real->real->bool) (z:real) (M:real) /\
                      (real_lt:real->real->bool) (M:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (F:bool) [213]
                        by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,162;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,161,213;
                    ~(?(x:real).
                          (real_lt:real->real->bool) (z:real) (x:real) /\
                          (real_lt:real->real->bool) (x:real) (y:real) /\
                          (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))) [214]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,160;
                    ((real_lt:real->real->bool) (z:real) (y:real)
                     ==> (?(x:real).
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_sub:real->real->real)
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (y:real))
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (z:real)) =
                              (real_mul:real->real->real)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (x:real))))
                    ==> (F:bool) [215]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-6" ((o) REWRITE_TAC list)),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,214;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),6,5,4,3,12,11,10,136,135,138,144,143,146,159,158,215;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real)) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))) [216]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,146,150,157;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ==> (F:bool) [217]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT]),6,5,4,3,12,11,10,136,135,138,144,143,146,216;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (z - X) * poly (poly_diff p) N")),6,5,4,3,12,11,10,136,135,138,144,143,146,149,217;
                ~((poly:(real)list->real->real) (p:(real)list) (z:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))) [218]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,145;
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [219]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,218;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,144,143,142,219;
              (real_lt:real->real->bool) (X:real) (N:real) /\
              (real_lt:real->real->bool) (N:real) (z:real) /\
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (X:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (F:bool) [220]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,136,135,138,141;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,138,140,220;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [221]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:real"))),6,5,4,3,12,11,10,136,135,138,139;
            ((real_lt:real->real->bool) (X:real) (z:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (X:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (X:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [222]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,138,221;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "X:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,136,135,138,222;
          (poly:(real)list->real->real) (p:(real)list) (z:real) =
          (real_of_num:num->real)0
          ==> (F:bool) [223]
          proof
            assume (poly:(real)list->real->real) (p:(real)list)
                   (z:real) =
                   (real_of_num:num->real)0 [224];
            !(M:real).
                (real_lt:real->real->bool) (X:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (z:real) /\
                ((real_sub:real->real->real) (z:real) (X:real) =
                 (real_of_num:num->real)0 \/
                 (poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (M:real) =
                 (real_of_num:num->real)0)
                ==> (F:bool) [225]
            proof
              let M be real;
              assume (real_lt:real->real->bool) (X:real) (M:real) /\
                     (real_lt:real->real->bool) (M:real) (z:real) /\
                     ((real_sub:real->real->real) (z:real) (X:real) =
                      (real_of_num:num->real)0 \/
                      (poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (M:real) =
                      (real_of_num:num->real)0) [226];
              (real_sub:real->real->real) (z:real) (X:real) =
              (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) (M:real) (z:real)
              ==> (real_lt:real->real->bool) (X:real) (M:real)
              ==> (F:bool) [227]
              proof
                assume (real_sub:real->real->real) (z:real) (X:real) =
                       (real_of_num:num->real)0 [228];
                assume (real_lt:real->real->bool) (M:real) (z:real) [229];
                assume (real_lt:real->real->bool) (X:real) (M:real) [230];
                (real_lt:real->real->bool) (X:real) (z:real)
                ==> (real_sub:real->real->real) (z:real) (X:real) =
                    (real_of_num:num->real)0
                ==> (F:bool) [231]
                  by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,136,135,224,230,229;
                (real_sub:real->real->real) (z:real) (X:real) =
                (real_of_num:num->real)0
                ==> (F:bool) [232]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (USE_THEN "Z-5" MP_TAC),6,5,4,3,12,11,10,136,135,224,230,229,231;
                (F:bool) [233]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,224,230,229,228,232;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,3,12,11,10,136,135,224,230,229,228,233;
              (poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
              (M:real) =
              (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) (M:real) (z:real)
              ==> (real_lt:real->real->bool) (X:real) (M:real)
              ==> (F:bool) [234]
              proof
                assume (poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                       (M:real) =
                       (real_of_num:num->real)0 [235];
                assume (real_lt:real->real->bool) (M:real) (z:real) [236];
                assume (real_lt:real->real->bool) (X:real) (M:real) [237];
                (real_lt:real->real->bool) (x:real) (X:real) /\
                (real_lt:real->real->bool) (X:real) (M:real) [238]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,224,237,236,235;
                ?(y:real).
                    (real_lt:real->real->bool) (x:real) (y:real) /\
                    (real_lt:real->real->bool) (y:real) (M:real) [239]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,136,135,224,237,236,235,238;
                (real_lt:real->real->bool) (x:real) (M:real) [240]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,224,237,236,235,239;
                (real_lt:real->real->bool) (M:real) (z:real) /\
                (real_lt:real->real->bool) (z:real) (y:real) [241]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,224,237,236,235;
                ?(y':real).
                    (real_lt:real->real->bool) (M:real) (y':real) /\
                    (real_lt:real->real->bool) (y':real) (y:real) [242]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,136,135,224,237,236,235,241;
                (real_lt:real->real->bool) (M:real) (y:real) [243]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,136,135,224,237,236,235,242;
                (real_lt:real->real->bool) (x:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (y:real) [244]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,136,135,224,237,236,235,240,243;
                (real_lt:real->real->bool) (x:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (y:real)
                ==> (F:bool) [245]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,136,135,224,237,236,235;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < M /\\  M < y")),6,5,4,3,12,11,10,136,135,224,237,236,235,244,245;
              (real_lt:real->real->bool) (X:real) (M:real) /\
              (real_lt:real->real->bool) (M:real) (z:real) /\
              ((real_sub:real->real->real) (z:real) (X:real) =
               (real_of_num:num->real)0 \/
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (M:real) =
               (real_of_num:num->real)0)
              ==> (F:bool) [246]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,136,135,224,227,234;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,136,135,224,226,246;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  ((real_sub:real->real->real) (z:real) (X:real) =
                   (real_of_num:num->real)0 \/
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x:real) =
                   (real_of_num:num->real)0)) [247]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,136,135,224,225;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real)) =
                  (real_of_num:num->real)0) [248]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ENTIRE]),6,5,4,3,12,11,10,136,135,224,247;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_of_num:num->real)0 =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [249]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x:real = y) <=> (y = x)")]),6,5,4,3,12,11,10,136,135,224,248;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [250]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,136,135,224,249;
            ((real_lt:real->real->bool) (X:real) (z:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (X:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (X:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [251]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,136,135,224,250;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "X:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,136,135,224,251;
          ~((real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
            (poly:(real)list->real->real) (p:(real)list) (z:real) =
            (real_of_num:num->real)0) [252]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,136,135,137,223;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y < x \\/ (x = y))")]),6,5,4,3,12,11,10,136,135,252;
        !(z:real).
            (real_lt:real->real->bool) (X:real) (z:real) /\
            (real_lt:real->real->bool) (z:real) (y:real)
            ==> (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) [253]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,134;
        (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (X:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))) /\
        (!(z:real).
             (real_lt:real->real->bool) (X:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [254]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,133,253;
        (real_lt:real->real->bool) (x:real) (X:real) /\
        (real_lt:real->real->bool) (X:real) (y:real) /\
        (poly:(real)list->real->real) (p:(real)list) (X:real) =
        (real_of_num:num->real)0 /\
        (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (X:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))) /\
        (!(z:real).
             (real_lt:real->real->bool) (X:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [255]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,254;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,255;
      (real_lt:real->real->bool) (x:real) (X:real) /\
      (real_lt:real->real->bool) (X:real) (y:real) /\
      (poly:(real)list->real->real) (p:(real)list) (X:real) =
      (real_of_num:num->real)0
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0))) [256]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,8,256;
    (?(x':real).
         (real_lt:real->real->bool) (x:real) (x':real) /\
         (real_lt:real->real->bool) (x':real) (y:real) /\
         (poly:(real)list->real->real) (p:(real)list) (x':real) =
         (real_of_num:num->real)0)
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0))) [257]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "X:real"))),6,5,4,3,7;
    ((real_lt:real->real->bool) (x:real) (y:real) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (x:real)) /\
     (real_lt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (y:real))
     ((real_of_num:num->real)0)
     ==> (?(x':real).
              (real_lt:real->real->bool) (x:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (y:real) /\
              (poly:(real)list->real->real) (p:(real)list) (x':real) =
              (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0))) [258]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,257;
    ((real_lt:real->real->bool) (x:real) (y:real) /\
     (real_gt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (x:real))
     ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (y:real))
     ((real_of_num:num->real)0)
     ==> (?(x':real).
              (real_lt:real->real->bool) (x:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (y:real) /\
              (poly:(real)list->real->real) (p:(real)list) (x':real) =
              (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0))) [259]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),6,5,4,3,258;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "y:real"]
     POLY_IVT_NEG)),6,5,4,3,259;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)


let pos_neg_neq_thm2 = prove_by_refinement(
  `!x y p. x < y ==> poly p x > &0 ==> poly p y < &0 ==>
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            ?X. x < X /\ X < y /\
              (!z. (z = X) ==> (poly p z = &0)) /\
              (!z. x < z /\ z < X ==> poly p z > &0) /\
              (!z. X < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:396:4:pos_neg_neq_thm2:0", {miz|!(x:real) (y:real) (p:(real)list). (x < y
==> poly p x > &0
==> poly p y < &0
==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
==> (exists X.
         x < X /\
         X < y /\
         (forall z. z = X ==> poly p z = &0) /\
         (forall z. x < z /\ z < X ==> poly p z > &0) /\
         (forall z. X < z /\ z < y ==> poly p z < &0)))
proof
  forall x y p.
      x < y
      ==> &0 < poly p x
      ==> poly p y < &0
      ==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
      ==> (exists X.
               x < X /\
               X < y /\
               (forall z. z = X ==> poly p z = &0) /\
               (forall z. x < z /\ z < X ==> &0 < poly p z) /\
               (forall z. X < z /\ z < y ==> poly p z < &0)) [sufficient]
  proof
    let x y be real;
    let p be (real)list;
    assume x < y [hyp];
    assume &0 < poly p x [hyp2];
    assume poly p y < &0 [hyp3];
    assume forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0) [hyp4];
    (x < y /\
     &0 < poly p x /\
     poly p y < &0 /\
     (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
     ==> (exists X.
              x < X /\
              X < y /\
              poly p X = &0 /\
              (forall z. x < z /\ z < X ==> &0 < poly p z) /\
              (forall z. X < z /\ z < y ==> poly p z < &0)))
    ==> (exists X.
             x < X /\
             X < y /\
             (forall z. z = X ==> poly p z = &0) /\
             (forall z. x < z /\ z < X ==> &0 < poly p z) /\
             (forall z. X < z /\ z < y ==> poly p z < &0)) [sufficient2]
    proof
      (exists X.
           x < X /\
           X < y /\
           poly p X = &0 /\
           (forall z. x < z /\ z < X ==> &0 < poly p z) /\
           (forall z. X < z /\ z < y ==> poly p z < &0))
      ==> (exists X.
               x < X /\
               X < y /\
               (forall z. z = X ==> poly p z = &0) /\
               (forall z. x < z /\ z < X ==> &0 < poly p z) /\
               (forall z. X < z /\ z < y ==> poly p z < &0)) [sufficient3]
      proof
        now [sufficient4]
          let X be real;
          assume x < X [hyp5];
          assume X < y [hyp6];
          assume poly p X = &0 [hyp7];
          assume forall z. x < z /\ z < X ==> &0 < poly p z [hyp8];
          assume forall z. X < z /\ z < y ==> poly p z < &0 [hyp9];
          thus exists X.
              x < X /\
              X < y /\
              (forall z. z = X ==> poly p z = &0) /\
              (forall z. x < z /\ z < X ==> &0 < poly p z) /\
              (forall z. X < z /\ z < y ==> poly p z < &0) by (EXISTS_TAC (parse_term "X") THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
        end;
      qed by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient3;
  qed by MP_TAC
    (ISPECL
       [parse_term "x:real"; parse_term "y:real"; parse_term "p:real list"]
       pos_neg_neq_thm), hyp, hyp2, hyp3, hyp4, sufficient2;
qed by REWRITE_TAC [real_gt], sufficient;
|miz}))]);;
(* }}} *)

let neg_pos_neq_thm = prove_by_refinement(
  `!x y p. x < y /\ poly p x < &0 /\ &0 < poly p y /\
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            ?X. x < X /\ X < y /\ (poly p X = &0) /\
              (!z. x < z /\ z < X ==> poly p z < &0) /\
              (!z. X < z /\ z < y ==> &0 < poly p z)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:415:4:neg_pos_neq_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool)
    ((poly:(real)list->real->real) (p:(real)list) (x:real))
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (y:real)) /\
    (!(z:real).
         (real_lt:real->real->bool) (x:real) (z:real) /\
         (real_lt:real->real->bool) (z:real) (y:real)
         ==> ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (z:real) =
               (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0)) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))) [1]
proof
  !(x:real) (y:real) (p:(real)list).
      (!(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)
           ==> ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real) =
                 (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0)) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))) [2]
  proof
    let x y be real;
    let p be (real)list;
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (y:real)) [4];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((real_of_num:num->real)0) [5];
    assume (real_lt:real->real->bool) (x:real) (y:real) [6];
    !(X:real).
        (real_lt:real->real->bool) (x:real) (X:real) /\
        (real_lt:real->real->bool) (X:real) (y:real) /\
        (poly:(real)list->real->real) (p:(real)list) (X:real) =
        (real_of_num:num->real)0
        ==> (?(X:real).
                 (real_lt:real->real->bool) (x:real) (X:real) /\
                 (real_lt:real->real->bool) (X:real) (y:real) /\
                 (poly:(real)list->real->real) (p:(real)list) (X:real) =
                 (real_of_num:num->real)0 /\
                 (!(z:real).
                      (real_lt:real->real->bool) (x:real) (z:real) /\
                      (real_lt:real->real->bool) (z:real) (X:real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((real_of_num:num->real)0)) /\
                 (!(z:real).
                      (real_lt:real->real->bool) (X:real) (z:real) /\
                      (real_lt:real->real->bool) (z:real) (y:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)))) [7]
    proof
      let X be real;
      assume (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 [8];
      (poly:(real)list->real->real) (p:(real)list) (X:real) =
      (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) (X:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (X:real)
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0)) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))) [9]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 [10];
        assume (real_lt:real->real->bool) (X:real) (y:real) [11];
        assume (real_lt:real->real->bool) (x:real) (X:real) [12];
        !(z:real).
            (real_lt:real->real->bool) (z:real) (X:real)
            ==> (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) [13]
        proof
          let z be real;
          assume (real_lt:real->real->bool) (z:real) (X:real) [14];
          assume (real_lt:real->real->bool) (x:real) (z:real) [15];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ==> (F:bool) [16]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real)) [17];
            !(N:real).
                (real_lt:real->real->bool) (x:real) (N:real) /\
                (real_lt:real->real->bool) (N:real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [18]
            proof
              let N be real;
              assume (real_lt:real->real->bool) (x:real) (N:real) /\
                     (real_lt:real->real->bool) (N:real) (z:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (z:real) (x:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (N:real)) [19];
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (real_lt:real->real->bool) (N:real) (z:real)
              ==> (real_lt:real->real->bool) (x:real) (N:real)
              ==> (F:bool) [20]
              proof
                assume (real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real)) =
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (N:real)) [21];
                assume (real_lt:real->real->bool) (N:real) (z:real) [22];
                assume (real_lt:real->real->bool) (x:real) (N:real) [23];
                (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (x:real))
                ((real_of_num:num->real)0)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (z:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    (x:real))) [24]
                  by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    (x:real))) [25]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,24;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real))) [26]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,25;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)))
                ==> (F:bool) [27]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                         ((poly:(real)list->real->real) (p:(real)list)
                         (x:real))) [28];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (x:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real))) [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),6,5,4,3,12,11,10,15,14,17,23,22,21,28,29;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [31]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real))
                           ((real_of_num:num->real)0) [32];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (z:real)
                           (x:real))
                           ((real_of_num:num->real)0) [33];
                    (real_lt:real->real->bool) (x:real) (z:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (x:real)) [34]
                      by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real)) [35]
                      by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,34;
                    (real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (x:real))
                    ==> (F:bool) [36]
                      by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ==> (F:bool) [37]
                      by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,33,32,35,37;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real) (z:real) (x:real))
                  ==> (F:bool) [38]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real)) [39];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_sub:real->real->real) (z:real)
                           (x:real)) [40];
                    !(M:real).
                        (real_lt:real->real->bool) (z:real) (M:real) /\
                        (real_lt:real->real->bool) (M:real) (X:real) /\
                        (real_sub:real->real->real)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (X:real) (z:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (M:real))
                        ==> (F:bool) [41]
                    proof
                      let M be real;
                      assume (real_lt:real->real->bool) (z:real)
                             (M:real) /\
                             (real_lt:real->real->bool) (M:real)
                             (X:real) /\
                             (real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (z:real)) =
                             (real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                             ((poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                             (M:real)) [42];
                      (real_sub:real->real->real)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (X:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (real_lt:real->real->bool) (M:real) (X:real)
                      ==> (real_lt:real->real->bool) (z:real) (M:real)
                      ==> (F:bool) [43]
                      proof
                        assume (real_sub:real->real->real)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (X:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (M:real)) [44];
                        assume (real_lt:real->real->bool) (M:real)
                               (X:real) [45];
                        assume (real_lt:real->real->bool) (z:real)
                               (M:real) [46];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ==> (real_lt:real->real->bool)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ((real_of_num:num->real)0) [47]
                          by MIZ3_HOL_CONTEXT ["Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44;
                        (real_lt:real->real->bool)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ((real_of_num:num->real)0) [48]
                          by MIZ3_HOL_BRANCHES ["Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,47;
                        (real_lt:real->real->bool)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ((real_of_num:num->real)0)
                        ==> (F:bool) [49]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_sub:real->real->real)
                                  ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (z:real)))
                                 ((real_of_num:num->real)0) [50];
                          (real_lt:real->real->bool) (z:real) (X:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real)) [51]
                            by MIZ3_HOL_CONTEXT ["Z-19"; "Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (X:real)
                          (z:real)) [52]
                            by MIZ3_HOL_BRANCHES ["Z-19"; "Z-18"; "Z-17"; "Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,51;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (X:real)
                          (z:real))
                          ==> (F:bool) [53]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_sub:real->real->real)
                                    (X:real)
                                   (z:real)) [54];
                            (real_sub:real->real->real)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)) =
                            (real_mul:real->real->real)
                            ((real_sub:real->real->real) (X:real)
                            (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)0)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real)))
                                ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (X:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real)))
                                ((real_of_num:num->real)0) [55]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45;
                            (real_lt:real->real->bool)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (X:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real)))
                                ((real_of_num:num->real)0) [56]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,55;
                            (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ((real_of_num:num->real)0) [57]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,56;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real) (X:real)
                                (z:real))
                                ((real_of_num:num->real)0)
                            ==> (F:bool) [58]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real)) [59];
                              assume (real_lt:real->real->bool)
                                     ((real_sub:real->real->real)
                                      (X:real)
                                     (z:real))
                                     ((real_of_num:num->real)0) [60];
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ==> (real_lt:real->real->bool)
                                  ((real_sub:real->real->real) (X:real)
                                  (z:real))
                                  ((real_of_num:num->real)0)
                              ==> (F:bool) [61]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50;
                              (real_lt:real->real->bool)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((real_of_num:num->real)0)
                              ==> (F:bool) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,61;
                              (F:bool) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,60,62;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM IGNORE),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,60,59,63;
                            (real_lt:real->real->bool)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ((real_of_num:num->real)0)
                            ==> (F:bool) [64]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real))
                                     ((real_of_num:num->real)0) [65];
                              (real_lt:real->real->bool) (N:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (M:real) [66]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65;
                              ?(y:real).
                                  (real_lt:real->real->bool) (N:real)
                                  (y:real) /\
                                  (real_lt:real->real->bool) (y:real)
                                  (M:real) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,66;
                              (real_lt:real->real->bool) (N:real)
                              (M:real) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,67;
                              (real_lt:real->real->bool) (N:real)
                              (M:real)
                              ==> (F:bool) [69]
                              proof
                                assume (real_lt:real->real->bool)
                                       (N:real)
                                       (M:real) [70];
                                !(K:real).
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (K:real) =
                                    (real_of_num:num->real)0
                                    ==> (F:bool) [71]
                                proof
                                  let K be real;
                                  assume (real_lt:real->real->bool)
                                         (N:real)
                                         (K:real) /\
                                         (real_lt:real->real->bool)
                                         (K:real)
                                         (M:real) /\
                                         (poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (K:real) =
                                         (real_of_num:num->real)0 [72];
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (real_lt:real->real->bool)
                                      (K:real)
                                      (M:real)
                                  ==> (real_lt:real->real->bool)
                                      (N:real)
                                      (K:real)
                                  ==> (F:bool) [73]
                                  proof
                                    assume (poly:(real)list->real->real)
                                           ((poly_diff:(real)list->(real)list)
                                           (p:(real)list))
                                           (K:real) =
                                           (real_of_num:num->real)0 [74];
                                    assume (real_lt:real->real->bool)
                                           (K:real)
                                           (M:real) [75];
                                    assume (real_lt:real->real->bool)
                                           (N:real)
                                           (K:real) [76];
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) /\
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) [77]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (K:real) [78]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,77;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) [79]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,78;
                                    (real_lt:real->real->bool) (M:real)
                                    (X:real) /\
                                    (real_lt:real->real->bool) (X:real)
                                    (y:real) [80]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (M:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [81]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,80;
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [82]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,81;
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [83]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,82;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (K:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [84]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,83;
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [85]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,84;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [86]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,79,85;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real)
                                    ==> (F:bool) [87]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < K /\\  K < y")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,76,75,74,86,87;
                                  (real_lt:real->real->bool) (N:real)
                                  (K:real) /\
                                  (real_lt:real->real->bool) (K:real)
                                  (M:real) /\
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (F:bool) [88]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,73;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,72,88;
                                ~(?(x:real).
                                      (real_lt:real->real->bool)
                                      (N:real)
                                      (x:real) /\
                                      (real_lt:real->real->bool)
                                      (x:real)
                                      (M:real) /\
                                      (poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                      (x:real) =
                                      (real_of_num:num->real)0) [89]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "K:real"))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,71;
                                ((real_lt:real->real->bool) (N:real)
                                 (M:real) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (N:real)) /\
                                 (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (M:real))
                                 ((real_of_num:num->real)0)
                                 ==> (?(x:real).
                                          (real_lt:real->real->bool)
                                          (N:real)
                                          (x:real) /\
                                          (real_lt:real->real->bool)
                                          (x:real)
                                          (M:real) /\
                                          (poly:(real)list->real->real)
                                          ((poly_diff:(real)list->(real)list)
                                          (p:(real)list))
                                          (x:real) =
                                          (real_of_num:num->real)0))
                                ==> (F:bool) [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,89;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "N:real"; parse_term "M:real"]
     (REWRITE_RULE [real_gt] POLY_IVT_NEG))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,70,90;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N < M")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,65,68,69;
                            ~((real_lt:real->real->bool)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((real_of_num:num->real)0) /\
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real)) \/
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (X:real)
                              (z:real)) /\
                              (real_lt:real->real->bool)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))
                              ((real_of_num:num->real)0)) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,58,64;
                            (real_lt:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (X:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ((real_of_num:num->real)0)
                            ==> (F:bool) [92]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,91;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(X - z) * poly (poly_diff p) M < &0")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,54,57,92;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < X - z")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,50,52,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 - poly p z < &0")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,46,45,44,48,49;
                      (real_lt:real->real->bool) (z:real) (M:real) /\
                      (real_lt:real->real->bool) (M:real) (X:real) /\
                      (real_sub:real->real->real)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (X:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (F:bool) [93]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,43;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,42,93;
                    ~(?(x:real).
                          (real_lt:real->real->bool) (z:real) (x:real) /\
                          (real_lt:real->real->bool) (x:real) (X:real) /\
                          (real_sub:real->real->real)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (X:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,41;
                    ((real_lt:real->real->bool) (z:real) (X:real)
                     ==> (?(x:real).
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (X:real) /\
                              (real_sub:real->real->real)
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (X:real))
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (z:real)) =
                              (real_mul:real->real->real)
                              ((real_sub:real->real->real) (X:real)
                              (z:real))
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (x:real))))
                    ==> (F:bool) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,94;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "X:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,17,23,22,21,28,40,39,95;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real)) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))) [96]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,15,14,17,23,22,21,28,31,38;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ==> (F:bool) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT]),6,5,4,3,12,11,10,15,14,17,23,22,21,28,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (z - x) * poly (poly_diff p) N")),6,5,4,3,12,11,10,15,14,17,23,22,21,28,30,97;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < poly p z - poly p x")),6,5,4,3,12,11,10,15,14,17,23,22,21,26,27;
              (real_lt:real->real->bool) (x:real) (N:real) /\
              (real_lt:real->real->bool) (N:real) (z:real) /\
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (F:bool) [98]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,15,14,17,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,17,19,98;
            ~(?(x':real).
                  (real_lt:real->real->bool) (x:real) (x':real) /\
                  (real_lt:real->real->bool) (x':real) (z:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (x:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x':real))) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:real"))),6,5,4,3,12,11,10,15,14,17,18;
            ((real_lt:real->real->bool) (x:real) (z:real)
             ==> (?(x':real).
                      (real_lt:real->real->bool) (x:real) (x':real) /\
                      (real_lt:real->real->bool) (x':real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real))))
            ==> (F:bool) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,17,99;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,17,100;
          (poly:(real)list->real->real) (p:(real)list) (z:real) =
          (real_of_num:num->real)0
          ==> (F:bool) [101]
          proof
            assume (poly:(real)list->real->real) (p:(real)list)
                   (z:real) =
                   (real_of_num:num->real)0 [102];
            !(M:real).
                (real_lt:real->real->bool) (z:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (X:real) /\
                ((real_sub:real->real->real) (X:real) (z:real) =
                 (real_of_num:num->real)0 \/
                 (poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (M:real) =
                 (real_of_num:num->real)0)
                ==> (F:bool) [103]
            proof
              let M be real;
              assume (real_lt:real->real->bool) (z:real) (M:real) /\
                     (real_lt:real->real->bool) (M:real) (X:real) /\
                     ((real_sub:real->real->real) (X:real) (z:real) =
                      (real_of_num:num->real)0 \/
                      (poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (M:real) =
                      (real_of_num:num->real)0) [104];
              (real_sub:real->real->real) (X:real) (z:real) =
              (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) (M:real) (X:real)
              ==> (real_lt:real->real->bool) (z:real) (M:real)
              ==> (F:bool) [105]
              proof
                assume (real_sub:real->real->real) (X:real) (z:real) =
                       (real_of_num:num->real)0 [106];
                assume (real_lt:real->real->bool) (M:real) (X:real) [107];
                assume (real_lt:real->real->bool) (z:real) (M:real) [108];
                (real_lt:real->real->bool) (z:real) (X:real)
                ==> (real_sub:real->real->real) (X:real) (z:real) =
                    (real_of_num:num->real)0
                ==> (F:bool) [109]
                  by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,15,14,102,108,107;
                (real_sub:real->real->real) (X:real) (z:real) =
                (real_of_num:num->real)0
                ==> (F:bool) [110]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (USE_THEN "Z-4" MP_TAC),6,5,4,3,12,11,10,15,14,102,108,107,109;
                (F:bool) [111]
                  by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,102,108,107,106,110;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,3,12,11,10,15,14,102,108,107,106,111;
              (poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
              (M:real) =
              (real_of_num:num->real)0
              ==> (real_lt:real->real->bool) (M:real) (X:real)
              ==> (real_lt:real->real->bool) (z:real) (M:real)
              ==> (F:bool) [112]
              proof
                assume (poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                       (M:real) =
                       (real_of_num:num->real)0 [113];
                assume (real_lt:real->real->bool) (M:real) (X:real) [114];
                assume (real_lt:real->real->bool) (z:real) (M:real) [115];
                (real_lt:real->real->bool) (x:real) (z:real) /\
                (real_lt:real->real->bool) (z:real) (M:real) [116]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,102,115,114,113;
                ?(y:real).
                    (real_lt:real->real->bool) (x:real) (y:real) /\
                    (real_lt:real->real->bool) (y:real) (M:real) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,15,14,102,115,114,113,116;
                (real_lt:real->real->bool) (x:real) (M:real) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,102,115,114,113,117;
                (real_lt:real->real->bool) (M:real) (X:real) /\
                (real_lt:real->real->bool) (X:real) (y:real) [119]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,102,115,114,113;
                ?(y':real).
                    (real_lt:real->real->bool) (M:real) (y':real) /\
                    (real_lt:real->real->bool) (y':real) (y:real) [120]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,15,14,102,115,114,113,119;
                (real_lt:real->real->bool) (M:real) (y:real) [121]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,15,14,102,115,114,113,120;
                (real_lt:real->real->bool) (x:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (y:real) [122]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,102,115,114,113,118,121;
                (real_lt:real->real->bool) (x:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (y:real)
                ==> (F:bool) [123]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,15,14,102,115,114,113;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < M /\\  M < y")),6,5,4,3,12,11,10,15,14,102,115,114,113,122,123;
              (real_lt:real->real->bool) (z:real) (M:real) /\
              (real_lt:real->real->bool) (M:real) (X:real) /\
              ((real_sub:real->real->real) (X:real) (z:real) =
               (real_of_num:num->real)0 \/
               (poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (M:real) =
               (real_of_num:num->real)0)
              ==> (F:bool) [124]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,102,105,112;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,15,14,102,104,124;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (X:real) /\
                  ((real_sub:real->real->real) (X:real) (z:real) =
                   (real_of_num:num->real)0 \/
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x:real) =
                   (real_of_num:num->real)0)) [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,15,14,102,103;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (X:real) /\
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (X:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real)) =
                  (real_of_num:num->real)0) [126]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ENTIRE]),6,5,4,3,12,11,10,15,14,102,125;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (X:real) /\
                  (real_of_num:num->real)0 =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (X:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x:real = y) <=> (y = x)")]),6,5,4,3,12,11,10,15,14,102,126;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (X:real) /\
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (X:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [128]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,15,14,102,127;
            ((real_lt:real->real->bool) (z:real) (X:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (X:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (X:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (X:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [129]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,15,14,102,128;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "X:real"]
     POLY_MVT)),6,5,4,3,12,11,10,15,14,102,129;
          ~((real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
            (poly:(real)list->real->real) (p:(real)list) (z:real) =
            (real_of_num:num->real)0) [130]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,15,14,16,101;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y < x \\/ (x = y))")]),6,5,4,3,12,11,10,15,14,130;
        !(z:real).
            (real_lt:real->real->bool) (x:real) (z:real) /\
            (real_lt:real->real->bool) (z:real) (X:real)
            ==> (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) [131]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,13;
        !(z:real).
            (real_lt:real->real->bool) (z:real) (y:real)
            ==> (real_lt:real->real->bool) (X:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) [132]
        proof
          let z be real;
          assume (real_lt:real->real->bool) (z:real) (y:real) [133];
          assume (real_lt:real->real->bool) (X:real) (z:real) [134];
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0)
          ==> (F:bool) [135]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real))
                   ((real_of_num:num->real)0) [136];
            !(N:real).
                (real_lt:real->real->bool) (X:real) (N:real) /\
                (real_lt:real->real->bool) (N:real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [137]
            proof
              let N be real;
              assume (real_lt:real->real->bool) (X:real) (N:real) /\
                     (real_lt:real->real->bool) (N:real) (z:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                     ((real_of_num:num->real)0) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (z:real) (X:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (N:real)) [138];
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (X:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (real_lt:real->real->bool) (N:real) (z:real)
              ==> (real_lt:real->real->bool) (X:real) (N:real)
              ==> (F:bool) [139]
              proof
                assume (real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                       ((real_of_num:num->real)0) =
                       (real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (N:real)) [140];
                assume (real_lt:real->real->bool) (N:real) (z:real) [141];
                assume (real_lt:real->real->bool) (X:real) (N:real) [142];
                (poly:(real)list->real->real) (p:(real)list) (z:real) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [143]
                proof
                  assume (poly:(real)list->real->real) (p:(real)list)
                         (z:real) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real) (z:real)
                         (X:real))
                         ((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                         (N:real)) [144];
                  (poly:(real)list->real->real) (p:(real)list) (z:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real)))
                      ((real_of_num:num->real)0) [145]
                    by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (N:real)))
                      ((real_of_num:num->real)0) [146]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,145;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ((real_of_num:num->real)0) [147]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,146;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (z:real) (X:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [148]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real)) [149];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (z:real)
                           (X:real))
                           ((real_of_num:num->real)0) [150];
                    (real_lt:real->real->bool) (X:real) (z:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (X:real)) [151]
                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,150,149;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real)) [152]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,150,149,151;
                    (real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (z:real) (X:real))
                    ==> (F:bool) [153]
                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,150,149;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ==> (F:bool) [154]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,150,149,153;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - X")),6,5,4,3,12,11,10,134,133,136,142,141,144,150,149,152,154;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_sub:real->real->real) (z:real) (X:real))
                  ==> (F:bool) [155]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (N:real))
                           ((real_of_num:num->real)0) [156];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_sub:real->real->real) (z:real)
                           (X:real)) [157];
                    !(M:real).
                        (real_lt:real->real->bool) (z:real) (M:real) /\
                        (real_lt:real->real->bool) (M:real) (y:real) /\
                        (real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (M:real))
                        ==> (F:bool) [158]
                    proof
                      let M be real;
                      assume (real_lt:real->real->bool) (z:real)
                             (M:real) /\
                             (real_lt:real->real->bool) (M:real)
                             (y:real) /\
                             (real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (z:real)) =
                             (real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                             ((poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                             (M:real)) [159];
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (real_lt:real->real->bool) (M:real) (y:real)
                      ==> (real_lt:real->real->bool) (z:real) (M:real)
                      ==> (F:bool) [160]
                      proof
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (M:real)) [161];
                        assume (real_lt:real->real->bool) (M:real)
                               (y:real) [162];
                        assume (real_lt:real->real->bool) (z:real)
                               (M:real) [163];
                        (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real))) [164]
                          by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real))) [165]
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-5" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,164;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))) [166]
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-12" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,165;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))
                        ==> (F:bool) [167]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_sub:real->real->real)
                                  ((poly:(real)list->real->real)
                                   (p:(real)list)
                                  (y:real))
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (z:real))) [168];
                          (real_lt:real->real->bool) (z:real) (y:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real)) [169]
                            by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-18"; "Z-17"; "Z-16"; "Z-15"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real)) [170]
                            by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-18"; "Z-17"; "Z-16"; "Z-15"] 1 (USE_THEN "Z-6" MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,169;
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ==> (F:bool) [171]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_sub:real->real->real)
                                    (y:real)
                                   (z:real)) [172];
                            (real_sub:real->real->real)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)) =
                            (real_mul:real->real->real)
                            ((real_sub:real->real->real) (y:real)
                            (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_sub:real->real->real)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (y:real))
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real)))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (y:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real))) [173]
                              by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_sub:real->real->real)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (y:real))
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (z:real)))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (y:real)
                                 (z:real))
                                ((poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                (M:real))) [174]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,173;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))) [175]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,174;
                            (real_lt:real->real->bool)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ((real_of_num:num->real)0)
                            ==> (real_lt:real->real->bool)
                                ((real_sub:real->real->real) (y:real)
                                (z:real))
                                ((real_of_num:num->real)0)
                            ==> (F:bool) [176]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real))
                                     ((real_of_num:num->real)0) [177];
                              assume (real_lt:real->real->bool)
                                     ((real_sub:real->real->real)
                                      (y:real)
                                     (z:real))
                                     ((real_of_num:num->real)0) [178];
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ==> (real_lt:real->real->bool)
                                  ((real_sub:real->real->real) (y:real)
                                  (z:real))
                                  ((real_of_num:num->real)0)
                              ==> (F:bool) [179]
                                by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168;
                              (real_lt:real->real->bool)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((real_of_num:num->real)0)
                              ==> (F:bool) [180]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,179;
                              (F:bool) [181]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,178,180;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM IGNORE),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,178,177,181;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real))
                            ==> (F:bool) [182]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                     (M:real)) [183];
                              (real_lt:real->real->bool) (N:real)
                              (z:real) /\
                              (real_lt:real->real->bool) (z:real)
                              (M:real) [184]
                                by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183;
                              ?(y:real).
                                  (real_lt:real->real->bool) (N:real)
                                  (y:real) /\
                                  (real_lt:real->real->bool) (y:real)
                                  (M:real) [185]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,184;
                              (real_lt:real->real->bool) (N:real)
                              (M:real) [186]
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,185;
                              (real_lt:real->real->bool) (N:real)
                              (M:real)
                              ==> (F:bool) [187]
                              proof
                                assume (real_lt:real->real->bool)
                                       (N:real)
                                       (M:real) [188];
                                !(K:real).
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (K:real) =
                                    (real_of_num:num->real)0
                                    ==> (F:bool) [189]
                                proof
                                  let K be real;
                                  assume (real_lt:real->real->bool)
                                         (N:real)
                                         (K:real) /\
                                         (real_lt:real->real->bool)
                                         (K:real)
                                         (M:real) /\
                                         (poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (K:real) =
                                         (real_of_num:num->real)0 [190];
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (real_lt:real->real->bool)
                                      (K:real)
                                      (M:real)
                                  ==> (real_lt:real->real->bool)
                                      (N:real)
                                      (K:real)
                                  ==> (F:bool) [191]
                                  proof
                                    assume (poly:(real)list->real->real)
                                           ((poly_diff:(real)list->(real)list)
                                           (p:(real)list))
                                           (K:real) =
                                           (real_of_num:num->real)0 [192];
                                    assume (real_lt:real->real->bool)
                                           (K:real)
                                           (M:real) [193];
                                    assume (real_lt:real->real->bool)
                                           (N:real)
                                           (K:real) [194];
                                    (real_lt:real->real->bool) (x:real)
                                    (X:real) /\
                                    (real_lt:real->real->bool) (X:real)
                                    (N:real) [195]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (N:real) [196]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,195;
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) [197]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,196;
                                    (real_lt:real->real->bool) (x:real)
                                    (N:real) /\
                                    (real_lt:real->real->bool) (N:real)
                                    (K:real) [198]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,197;
                                    ?(y:real).
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        (y:real) /\
                                        (real_lt:real->real->bool)
                                        (y:real)
                                        (K:real) [199]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,198;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) [200]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,199;
                                    (real_lt:real->real->bool) (K:real)
                                    (M:real) /\
                                    (real_lt:real->real->bool) (M:real)
                                    (y:real) [201]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192;
                                    ?(y':real).
                                        (real_lt:real->real->bool)
                                        (K:real)
                                        (y':real) /\
                                        (real_lt:real->real->bool)
                                        (y':real)
                                        (y:real) [202]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,201;
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [203]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,202;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real) [204]
                                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,200,203;
                                    (real_lt:real->real->bool) (x:real)
                                    (K:real) /\
                                    (real_lt:real->real->bool) (K:real)
                                    (y:real)
                                    ==> (F:bool) [205]
                                      by MIZ3_HOL_CONTEXT ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < K /\\  K < y")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,194,193,192,204,205;
                                  (real_lt:real->real->bool) (N:real)
                                  (K:real) /\
                                  (real_lt:real->real->bool) (K:real)
                                  (M:real) /\
                                  (poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                  (K:real) =
                                  (real_of_num:num->real)0
                                  ==> (F:bool) [206]
                                    by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,191;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,190,206;
                                ~(?(x:real).
                                      (real_lt:real->real->bool)
                                      (N:real)
                                      (x:real) /\
                                      (real_lt:real->real->bool)
                                      (x:real)
                                      (M:real) /\
                                      (poly:(real)list->real->real)
                                      ((poly_diff:(real)list->(real)list)
                                      (p:(real)list))
                                      (x:real) =
                                      (real_of_num:num->real)0) [207]
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "K:real"))),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,189;
                                ((real_lt:real->real->bool) (N:real)
                                 (M:real) /\
                                 (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (N:real))
                                 ((real_of_num:num->real)0) /\
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (M:real))
                                 ==> (?(x:real).
                                          (real_lt:real->real->bool)
                                          (N:real)
                                          (x:real) /\
                                          (real_lt:real->real->bool)
                                          (x:real)
                                          (M:real) /\
                                          (poly:(real)list->real->real)
                                          ((poly_diff:(real)list->(real)list)
                                          (p:(real)list))
                                          (x:real) =
                                          (real_of_num:num->real)0))
                                ==> (F:bool) [208]
                                  by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,207;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "N:real"; parse_term "M:real"]
     (REWRITE_RULE [real_gt] POLY_IVT_POS))),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,188,208;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N < M")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,183,186,187;
                            ~((real_lt:real->real->bool)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((real_of_num:num->real)0) /\
                              (real_lt:real->real->bool)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))
                              ((real_of_num:num->real)0) \/
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_sub:real->real->real) (y:real)
                              (z:real)) /\
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (M:real))) [209]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,176,182;
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (y:real)
                             (z:real))
                            ((poly:(real)list->real->real)
                             ((poly_diff:(real)list->(real)list)
                             (p:(real)list))
                            (M:real)))
                            ==> (F:bool) [210]
                              by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT]),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,209;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (y - z) * poly (poly_diff p) M")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,172,175,210;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,168,170,171;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "&0 < poly p y - poly p z")),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,163,162,161,166,167;
                      (real_lt:real->real->bool) (z:real) (M:real) /\
                      (real_lt:real->real->bool) (M:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (M:real))
                      ==> (F:bool) [211]
                        by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,160;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,159,211;
                    ~(?(x:real).
                          (real_lt:real->real->bool) (z:real) (x:real) /\
                          (real_lt:real->real->bool) (x:real) (y:real) /\
                          (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))) [212]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,158;
                    ((real_lt:real->real->bool) (z:real) (y:real)
                     ==> (?(x:real).
                              (real_lt:real->real->bool) (z:real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_sub:real->real->real)
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (y:real))
                              ((poly:(real)list->real->real)
                               (p:(real)list)
                              (z:real)) =
                              (real_mul:real->real->real)
                              ((real_sub:real->real->real) (y:real)
                              (z:real))
                              ((poly:(real)list->real->real)
                               ((poly_diff:(real)list->(real)list)
                               (p:(real)list))
                              (x:real))))
                    ==> (F:bool) [213]
                      by MIZ3_HOL_BRANCHES ["Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-6" ((o) REWRITE_TAC list)),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,212;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),6,5,4,3,12,11,10,134,133,136,142,141,144,157,156,213;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real)) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (X:real)) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (N:real))
                    ((real_of_num:num->real)0)) [214]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,144,148,155;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [215]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),6,5,4,3,12,11,10,134,133,136,142,141,144,214;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - X) * poly (poly_diff p) N < &0")),6,5,4,3,12,11,10,134,133,136,142,141,144,147,215;
                ~((poly:(real)list->real->real) (p:(real)list) (z:real) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (N:real))) [216]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,143;
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (X:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (N:real))
                ==> (F:bool) [217]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,216;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,142,141,140,217;
              (real_lt:real->real->bool) (X:real) (N:real) /\
              (real_lt:real->real->bool) (N:real) (z:real) /\
              (real_sub:real->real->real)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0) =
              (real_mul:real->real->real)
              ((real_sub:real->real->real) (z:real) (X:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (N:real))
              ==> (F:bool) [218]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,12,11,10,134,133,136,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,136,138,218;
            ~(?(x:real).
                  (real_lt:real->real->bool) (X:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (X:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [219]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:real"))),6,5,4,3,12,11,10,134,133,136,137;
            ((real_lt:real->real->bool) (X:real) (z:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (X:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (X:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (X:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [220]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,136,219;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "X:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,134,133,136,220;
          (real_of_num:num->real)0 =
          (poly:(real)list->real->real) (p:(real)list) (z:real)
          ==> (F:bool) [221]
          proof
            assume (real_of_num:num->real)0 =
                   (poly:(real)list->real->real) (p:(real)list)
                   (z:real) [222];
            (poly:(real)list->real->real) (p:(real)list) (z:real) =
            (real_of_num:num->real)0
            ==> (F:bool) [223]
            proof
              assume (poly:(real)list->real->real) (p:(real)list)
                     (z:real) =
                     (real_of_num:num->real)0 [224];
              !(M:real).
                  (real_lt:real->real->bool) (X:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (z:real) /\
                  ((real_sub:real->real->real) (z:real) (X:real) =
                   (real_of_num:num->real)0 \/
                   (poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (M:real) =
                   (real_of_num:num->real)0)
                  ==> (F:bool) [225]
              proof
                let M be real;
                assume (real_lt:real->real->bool) (X:real) (M:real) /\
                       (real_lt:real->real->bool) (M:real) (z:real) /\
                       ((real_sub:real->real->real) (z:real) (X:real) =
                        (real_of_num:num->real)0 \/
                        (poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                        (M:real) =
                        (real_of_num:num->real)0) [226];
                (real_sub:real->real->real) (z:real) (X:real) =
                (real_of_num:num->real)0
                ==> (real_lt:real->real->bool) (M:real) (z:real)
                ==> (real_lt:real->real->bool) (X:real) (M:real)
                ==> (F:bool) [227]
                proof
                  assume (real_sub:real->real->real) (z:real) (X:real) =
                         (real_of_num:num->real)0 [228];
                  assume (real_lt:real->real->bool) (M:real) (z:real) [229];
                  assume (real_lt:real->real->bool) (X:real) (M:real) [230];
                  (real_lt:real->real->bool) (X:real) (z:real)
                  ==> (real_sub:real->real->real) (z:real) (X:real) =
                      (real_of_num:num->real)0
                  ==> (F:bool) [231]
                    by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] (REAL_ARITH_TAC),6,5,4,3,12,11,10,134,133,224,230,229;
                  (real_sub:real->real->real) (z:real) (X:real) =
                  (real_of_num:num->real)0
                  ==> (F:bool) [232]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (USE_THEN "Z-5" MP_TAC),6,5,4,3,12,11,10,134,133,224,230,229,231;
                  (F:bool) [233]
                    by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,224,230,229,228,232;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),6,5,4,3,12,11,10,134,133,224,230,229,228,233;
                (poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
                (M:real) =
                (real_of_num:num->real)0
                ==> (real_lt:real->real->bool) (M:real) (z:real)
                ==> (real_lt:real->real->bool) (X:real) (M:real)
                ==> (F:bool) [234]
                proof
                  assume (poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                         (M:real) =
                         (real_of_num:num->real)0 [235];
                  assume (real_lt:real->real->bool) (M:real) (z:real) [236];
                  assume (real_lt:real->real->bool) (X:real) (M:real) [237];
                  (real_lt:real->real->bool) (x:real) (X:real) /\
                  (real_lt:real->real->bool) (X:real) (M:real) [238]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,224,237,236,235;
                  ?(y:real).
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_lt:real->real->bool) (y:real) (M:real) [239]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,134,133,224,237,236,235,238;
                  (real_lt:real->real->bool) (x:real) (M:real) [240]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,224,237,236,235,239;
                  (real_lt:real->real->bool) (M:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real) [241]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,224,237,236,235;
                  ?(y':real).
                      (real_lt:real->real->bool) (M:real) (y':real) /\
                      (real_lt:real->real->bool) (y':real) (y:real) [242]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),6,5,4,3,12,11,10,134,133,224,237,236,235,241;
                  (real_lt:real->real->bool) (M:real) (y:real) [243]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),6,5,4,3,12,11,10,134,133,224,237,236,235,242;
                  (real_lt:real->real->bool) (x:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (y:real) [244]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,134,133,224,237,236,235,240,243;
                  (real_lt:real->real->bool) (x:real) (M:real) /\
                  (real_lt:real->real->bool) (M:real) (y:real)
                  ==> (F:bool) [245]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,12,11,10,134,133,224,237,236,235;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < M /\\  M < y")),6,5,4,3,12,11,10,134,133,224,237,236,235,244,245;
                (real_lt:real->real->bool) (X:real) (M:real) /\
                (real_lt:real->real->bool) (M:real) (z:real) /\
                ((real_sub:real->real->real) (z:real) (X:real) =
                 (real_of_num:num->real)0 \/
                 (poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (M:real) =
                 (real_of_num:num->real)0)
                ==> (F:bool) [246]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,134,133,224,227,234;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,12,11,10,134,133,224,226,246;
              ~(?(x:real).
                    (real_lt:real->real->bool) (X:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    ((real_sub:real->real->real) (z:real) (X:real) =
                     (real_of_num:num->real)0 \/
                     (poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (x:real) =
                     (real_of_num:num->real)0)) [247]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "M:real"))),6,5,4,3,12,11,10,134,133,224,225;
              ~(?(x:real).
                    (real_lt:real->real->bool) (X:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real)) =
                    (real_of_num:num->real)0) [248]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ENTIRE]),6,5,4,3,12,11,10,134,133,224,247;
              ~(?(x:real).
                    (real_lt:real->real->bool) (X:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_of_num:num->real)0 =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))) [249]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x:real = y) <=> (y = x)")]),6,5,4,3,12,11,10,134,133,224,248;
              ~(?(x:real).
                    (real_lt:real->real->bool) (X:real) (x:real) /\
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_sub:real->real->real)
                    ((real_of_num:num->real)0)
                    ((real_of_num:num->real)0) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (z:real) (X:real))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))) [250]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),6,5,4,3,12,11,10,134,133,224,249;
              ((real_lt:real->real->bool) (X:real) (z:real)
               ==> (?(x:real).
                        (real_lt:real->real->bool) (X:real) (x:real) /\
                        (real_lt:real->real->bool) (x:real) (z:real) /\
                        (real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((poly:(real)list->real->real) (p:(real)list)
                        (X:real)) =
                        (real_mul:real->real->real)
                        ((real_sub:real->real->real) (z:real) (X:real))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real))))
              ==> (F:bool) [251]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,134,133,224,250;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "X:real"; parse_term "z:real"]
     POLY_MVT)),6,5,4,3,12,11,10,134,133,224,251;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),6,5,4,3,12,11,10,134,133,222,223;
          ~((real_lt:real->real->bool)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0) \/
            (real_of_num:num->real)0 =
            (poly:(real)list->real->real) (p:(real)list) (z:real)) [252]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,134,133,135,221;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y < x \\/ (x = y))")]),6,5,4,3,12,11,10,134,133,252;
        !(z:real).
            (real_lt:real->real->bool) (X:real) (z:real) /\
            (real_lt:real->real->bool) (z:real) (y:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) [253]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,12,11,10,132;
        (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (X:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) /\
        (!(z:real).
             (real_lt:real->real->bool) (X:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))) [254]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,3,12,11,10,131,253;
        (real_lt:real->real->bool) (x:real) (X:real) /\
        (real_lt:real->real->bool) (X:real) (y:real) /\
        (poly:(real)list->real->real) (p:(real)list) (X:real) =
        (real_of_num:num->real)0 /\
        (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (X:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) /\
        (!(z:real).
             (real_lt:real->real->bool) (X:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))) [255]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,11,10,254;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X")),6,5,4,3,12,11,10,255;
      (real_lt:real->real->bool) (x:real) (X:real) /\
      (real_lt:real->real->bool) (X:real) (y:real) /\
      (poly:(real)list->real->real) (p:(real)list) (X:real) =
      (real_of_num:num->real)0
      ==> (?(X:real).
               (real_lt:real->real->bool) (x:real) (X:real) /\
               (real_lt:real->real->bool) (X:real) (y:real) /\
               (poly:(real)list->real->real) (p:(real)list) (X:real) =
               (real_of_num:num->real)0 /\
               (!(z:real).
                    (real_lt:real->real->bool) (x:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (X:real)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                        ((real_of_num:num->real)0)) /\
               (!(z:real).
                    (real_lt:real->real->bool) (X:real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real)))) [256]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),6,5,4,3,8,256;
    (?(x':real).
         (real_lt:real->real->bool) (x:real) (x':real) /\
         (real_lt:real->real->bool) (x':real) (y:real) /\
         (poly:(real)list->real->real) (p:(real)list) (x':real) =
         (real_of_num:num->real)0)
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0)) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))) [257]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "X:real"))),6,5,4,3,7;
    ((real_lt:real->real->bool) (x:real) (y:real) /\
     (real_lt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (x:real))
     ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (y:real))
     ==> (?(x':real).
              (real_lt:real->real->bool) (x:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (y:real) /\
              (poly:(real)list->real->real) (p:(real)list) (x':real) =
              (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0)) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))) [258]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,257;
    ((real_lt:real->real->bool) (x:real) (y:real) /\
     (real_lt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (x:real))
     ((real_of_num:num->real)0) /\
     (real_gt:real->real->bool)
     ((poly:(real)list->real->real) (p:(real)list) (y:real))
     ((real_of_num:num->real)0)
     ==> (?(x':real).
              (real_lt:real->real->bool) (x:real) (x':real) /\
              (real_lt:real->real->bool) (x':real) (y:real) /\
              (poly:(real)list->real->real) (p:(real)list) (x':real) =
              (real_of_num:num->real)0))
    ==> (?(X:real).
             (real_lt:real->real->bool) (x:real) (X:real) /\
             (real_lt:real->real->bool) (X:real) (y:real) /\
             (poly:(real)list->real->real) (p:(real)list) (X:real) =
             (real_of_num:num->real)0 /\
             (!(z:real).
                  (real_lt:real->real->bool) (x:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (X:real)
                  ==> (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((real_of_num:num->real)0)) /\
             (!(z:real).
                  (real_lt:real->real->bool) (X:real) (z:real) /\
                  (real_lt:real->real->bool) (z:real) (y:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))) [259]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),6,5,4,3,258;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "y:real"]
     POLY_IVT_POS)),6,5,4,3,259;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let neg_pos_neq_thm2 = prove_by_refinement(
  `!x y p. x < y ==> poly p x < &0 ==> poly p y > &0 ==>
            (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
            ?X. x < X /\ X < y /\
              (!z. (z = X) ==> (poly p z = &0)) /\
              (!z. x < z /\ z < X ==> poly p z < &0) /\
              (!z. X < z /\ z < y ==> poly p z > &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:619:4:neg_pos_neq_thm2:0", {miz|!(x:real) (y:real) (p:(real)list). (x < y
==> poly p x < &0
==> poly p y > &0
==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
==> (exists X.
         x < X /\
         X < y /\
         (forall z. z = X ==> poly p z = &0) /\
         (forall z. x < z /\ z < X ==> poly p z < &0) /\
         (forall z. X < z /\ z < y ==> poly p z > &0)))
proof
  forall x y p.
      x < y
      ==> poly p x < &0
      ==> &0 < poly p y
      ==> (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
      ==> (exists X.
               x < X /\
               X < y /\
               (forall z. z = X ==> poly p z = &0) /\
               (forall z. x < z /\ z < X ==> poly p z < &0) /\
               (forall z. X < z /\ z < y ==> &0 < poly p z)) [sufficient]
  proof
    let x y be real;
    let p be (real)list;
    assume x < y [hyp];
    assume poly p x < &0 [hyp2];
    assume &0 < poly p y [hyp3];
    assume forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0) [hyp4];
    (x < y /\
     poly p x < &0 /\
     &0 < poly p y /\
     (forall z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0))
     ==> (exists X.
              x < X /\
              X < y /\
              poly p X = &0 /\
              (forall z. x < z /\ z < X ==> poly p z < &0) /\
              (forall z. X < z /\ z < y ==> &0 < poly p z)))
    ==> (exists X.
             x < X /\
             X < y /\
             (forall z. z = X ==> poly p z = &0) /\
             (forall z. x < z /\ z < X ==> poly p z < &0) /\
             (forall z. X < z /\ z < y ==> &0 < poly p z)) [sufficient2]
    proof
      (exists X.
           x < X /\
           X < y /\
           poly p X = &0 /\
           (forall z. x < z /\ z < X ==> poly p z < &0) /\
           (forall z. X < z /\ z < y ==> &0 < poly p z))
      ==> (exists X.
               x < X /\
               X < y /\
               (forall z. z = X ==> poly p z = &0) /\
               (forall z. x < z /\ z < X ==> poly p z < &0) /\
               (forall z. X < z /\ z < y ==> &0 < poly p z)) [sufficient3]
      proof
        now [sufficient4]
          let X be real;
          assume x < X [hyp5];
          assume X < y [hyp6];
          assume poly p X = &0 [hyp7];
          assume forall z. x < z /\ z < X ==> poly p z < &0 [hyp8];
          assume forall z. X < z /\ z < y ==> &0 < poly p z [hyp9];
          thus exists X.
              x < X /\
              X < y /\
              (forall z. z = X ==> poly p z = &0) /\
              (forall z. x < z /\ z < X ==> poly p z < &0) /\
              (forall z. X < z /\ z < y ==> &0 < poly p z) by (EXISTS_TAC (parse_term "X") THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
        end;
      qed by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient3;
  qed by MP_TAC
    (ISPECL
       [parse_term "x:real"; parse_term "y:real"; parse_term "p:real list"]
       neg_pos_neq_thm), hyp, hyp2, hyp3, hyp4, sufficient2;
qed by REWRITE_TAC [real_gt], sufficient;
|miz}))]);;
(* }}} *)


let lt_nz_thm = prove_by_refinement(
  `(!x. x1 < x /\ x < x2 ==> poly p x < &0) ==> (!x. x1 < x /\ x < x2 ==> ~(poly p x = &0))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:639:4:lt_nz_thm:0", {miz|parameter x1 x2 be real;
parameter p be (real)list;
(forall x. x1 < x /\ x < x2 ==> poly p x < &0)
==> (forall x. x1 < x /\ x < x2 ==> ~(poly p x = &0)) by MESON_TAC [REAL_LT_NZ];
|miz}))]);;
(* }}} *)

let gt_nz_thm = prove_by_refinement(
  `(!x. x1 < x /\ x < x2 ==> poly p x > &0) ==> (!x. x1 < x /\ x < x2 ==> ~(poly p x = &0))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:647:4:gt_nz_thm:0", {miz|parameter x1 x2 be real;
parameter p be (real)list;
(forall x. x1 < x /\ x < x2 ==> poly p x > &0)
==> (forall x. x1 < x /\ x < x2 ==> ~(poly p x = &0)) by MESON_TAC [REAL_LT_NZ; real_gt];
|miz}))]);;
(* }}} *)

let eq_eq_false_thm = prove_by_refinement(
  `!x y p. x < y ==> (poly p x = &0) ==> (poly p y = &0) ==>
       (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==> F`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:655:4:eq_eq_false_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0
    ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
        (real_of_num:num->real)0
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
    ==> (F:bool) [1]
proof
  let x y be real;
  let p be (real)list;
  (real_lt:real->real->bool) (x:real) (y:real)
  ==> (?(x':real).
           (real_lt:real->real->bool) (x:real) (x':real) /\
           (real_lt:real->real->bool) (x':real) (y:real) /\
           (real_sub:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
           (real_mul:real->real->real)
           ((real_sub:real->real->real) (y:real) (x:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real)))
  ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
      (real_of_num:num->real)0
  ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
      (real_of_num:num->real)0
  ==> (!(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)
           ==> ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real) =
                 (real_of_num:num->real)0))
  ==> (F:bool) [2]
  proof
    assume (real_lt:real->real->bool) (x:real) (y:real) [3];
    !(x':real).
        (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
        ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
            (real_of_num:num->real)0
        ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
            (real_of_num:num->real)0
        ==> (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (y:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
        ==> (real_lt:real->real->bool) (x':real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (x':real)
        ==> (F:bool) [4]
    proof
      let x' be real;
      assume !(z:real).
                 (real_lt:real->real->bool) (x:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (y:real)
                 ==> ~((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                       (z:real) =
                       (real_of_num:num->real)0) [5];
      assume (poly:(real)list->real->real) (p:(real)list) (y:real) =
             (real_of_num:num->real)0 [6];
      assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
             (real_of_num:num->real)0 [7];
      assume (real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (y:real))
             ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
             (real_mul:real->real->real)
             ((real_sub:real->real->real) (y:real) (x:real))
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x':real)) [8];
      assume (real_lt:real->real->bool) (x':real) (y:real) [9];
      assume (real_lt:real->real->bool) (x:real) (x':real) [10];
      (real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_neg:real->real) ((real_of_num:num->real)0)) =
      (real_of_num:num->real)0 [11]
        by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),3,10,9,8,7,6,5;
      (real_add:real->real->real)
      ((poly:(real)list->real->real) (p:(real)list) (y:real))
      ((real_neg:real->real)
      ((poly:(real)list->real->real) (p:(real)list) (x:real))) =
      (real_of_num:num->real)0 [12]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),3,10,9,8,7,6,5,11;
      (real_sub:real->real->real)
      ((poly:(real)list->real->real) (p:(real)list) (y:real))
      ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
      (real_of_num:num->real)0 [13]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [real_sub]),3,10,9,8,7,6,5,12;
      (!(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)
           ==> ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (z:real) =
                 (real_of_num:num->real)0))
      ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
          (real_of_num:num->real)0
      ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
          (real_of_num:num->real)0
      ==> (real_of_num:num->real)0 =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (y:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
      ==> (F:bool) [14]
      proof
        assume !(z:real).
                   (real_lt:real->real->bool) (x:real) (z:real) /\
                   (real_lt:real->real->bool) (z:real) (y:real)
                   ==> ~((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                         (z:real) =
                         (real_of_num:num->real)0) [15];
        assume (poly:(real)list->real->real) (p:(real)list) (y:real) =
               (real_of_num:num->real)0 [16];
        assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0 [17];
        assume (real_of_num:num->real)0 =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (y:real) (x:real))
               ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [18];
        (real_lt:real->real->bool) (x:real) (y:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (y:real) (x:real)) [19]
          by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),3,10,9,18,17,16,15;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real) (y:real) (x:real)) [20]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-6" MP_TAC),3,10,9,18,17,16,15,19;
        (real_of_num:num->real)0 =
        (poly:(real)list->real->real) (p:(real)list) (y:real)
        ==> (real_of_num:num->real)0 =
            (poly:(real)list->real->real) (p:(real)list) (x:real)
        ==> (real_mul:real->real->real)
            ((real_sub:real->real->real) (y:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real)) =
            (real_of_num:num->real)0
        ==> ((real_lt:real->real->bool) (x:real) (x':real) /\
             (real_lt:real->real->bool) (x':real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real) =
                   (real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (y:real) (x:real))
        ==> (F:bool) [21]
        proof
          assume (real_of_num:num->real)0 =
                 (poly:(real)list->real->real) (p:(real)list) (y:real) [22];
          assume (real_of_num:num->real)0 =
                 (poly:(real)list->real->real) (p:(real)list) (x:real) [23];
          assume (real_mul:real->real->real)
                 ((real_sub:real->real->real) (y:real) (x:real))
                 ((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (x':real)) =
                 (real_of_num:num->real)0 [24];
          ~((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real) =
            (real_of_num:num->real)0)
          ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_sub:real->real->real) (y:real) (x:real)) [25]
          proof
            assume ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (x':real) =
                     (real_of_num:num->real)0) [26];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (y:real) (x:real))
            ==> (F:bool) [27]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_sub:real->real->real) (y:real) (x:real)) [28];
            qed
              by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_LT_IMP_NZ]),3,10,9,24,26,28;
          qed
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; ""] 1 (STRIP_TAC),3,10,9,24,26,27;
          ((real_lt:real->real->bool) (x:real) (x':real) /\
           (real_lt:real->real->bool) (x':real) (y:real)
           ==> ~((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                 (x':real) =
                 (real_of_num:num->real)0))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (y:real) (x:real))
          ==> (F:bool) [29]
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"] 1 (ASM_REWRITE_TAC []),3,10,9,24,25;
        qed
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (POP_ASSUM IGNORE),3,10,9,24,23,22,29;
        ((real_lt:real->real->bool) (x:real) (x':real) /\
         (real_lt:real->real->bool) (x':real) (y:real)
         ==> ~((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real) =
               (real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (y:real) (x:real))
        ==> (F:bool) [30]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (RULE_ASSUM_TAC GSYM),3,10,9,18,17,16,21;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real) (y:real) (x:real))
        ==> (F:bool) [31]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM ((o) MP_TAC (ISPEC (parse_term "x':real")))),3,10,9,18,17,16,15,30;
      qed
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CLAIM (parse_term "&0 < y - x")),3,10,9,18,17,16,15,20,31;
      (real_sub:real->real->real)
      ((poly:(real)list->real->real) (p:(real)list) (y:real))
      ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
      (real_of_num:num->real)0
      ==> (F:bool) [32]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN ((o) REWRITE_ASSUMS list)),3,10,9,8,7,6,5,14;
      (F:bool) [33]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CLAIM (parse_term "poly p y - poly p x = &0")),3,10,9,8,7,6,5,13,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),3,10,9,8,7,6,5,33;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun x ->
     then_ (MP_TAC (MATCH_MP (ISPEC (parse_term "p:real list") POLY_MVT) x))
       (ASSUME_TAC x))),2;
|miz}))]);;

(* }}} *)

let neg_zero_neg_thm = prove_by_refinement(
  `!x y p. x < y ==> poly p x < &0 ==> (poly p y = &0) ==>
     (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
     (!z. x < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:683:4:neg_zero_neg_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_of_num:num->real)0)
    ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
        (real_of_num:num->real)0
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
          (real_of_num:num->real)0
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (poly:(real)list->real->real) (p:(real)list) (y:real) =
           (real_of_num:num->real)0 [6];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((real_of_num:num->real)0) [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ==> (F:bool) [9]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real) (p:(real)list) (z:real)) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (z:real)
          ==> (real_lt:real->real->bool) (x:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
               ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (z:real) [13];
        assume (real_lt:real->real->bool) (x:real) (x':real) [14];
        (real_lt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0)
        ==> (F:bool) [18]
        proof
          assume (real_gt:real->real->bool)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real)))
                 ((real_of_num:num->real)0) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_gt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)))
              ((real_of_num:num->real)0)
          ==> (real_gt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (z:real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [27]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_sub:real->real->real) (z:real) (x:real)) [28];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))
              ((real_of_num:num->real)0) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))
              ((real_of_num:num->real)0) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,28,29;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,24,23,28,30;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0)
              ==> (F:bool) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_ANTISYM]),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x' < &0")),8,7,6,5,4,3,10,14,13,12,19,24,23,28,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,24,23,26,27;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real))
          ==> (F:bool) [33]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [34];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (z:real) (x:real)) [35];
            !(x'':real).
                (real_sub:real->real->real) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (y:real)
                ==> (real_lt:real->real->bool) (z:real) (x'':real)
                ==> (F:bool) [36]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real) (z:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [37];
              assume (real_lt:real->real->bool) (x'':real) (y:real) [38];
              assume (real_lt:real->real->bool) (z:real) (x'':real) [39];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [40]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0) [41]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,40;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0)
              ==> (F:bool) [42]
              proof
                assume (real_lt:real->real->bool)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real)))
                       ((real_of_num:num->real)0) [43];
                (real_lt:real->real->bool) (z:real) (y:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real)) [44]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real)) [45]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,44;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real))
                ==> (F:bool) [46]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (y:real)
                         (z:real)) [47];
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38;
                  (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,48;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,49;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [51]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [52];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (y:real)
                           (z:real))
                           ((real_of_num:num->real)0) [53];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                    ==> (F:bool) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,53,52,54;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [55]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [56];
                    (real_lt:real->real->bool) (x':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x'':real) [57]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56;
                    ?(y:real).
                        (real_lt:real->real->bool) (x':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x'':real) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,57;
                    (real_lt:real->real->bool) (x':real) (x'':real) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,58;
                    (real_lt:real->real->bool) (x':real) (x'':real)
                    ==> (F:bool) [60]
                    proof
                      assume (real_lt:real->real->bool) (x':real)
                             (x'':real) [61];
                      (real_lt:real->real->bool) (x':real) (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                      ==> (real_lt:real->real->bool)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_sub:real->real->real)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                      ==> (real_lt:real->real->bool) (x'':real)
                          (y:real)
                      ==> (real_lt:real->real->bool) (z:real)
                          (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (z:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (x:real)))
                      ==> ((real_lt:real->real->bool) (x':real)
                           (x'':real) /\
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x':real)) /\
                           (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0)
                           ==> (?(x:real).
                                    (real_lt:real->real->bool)
                                    (x':real)
                                    (x:real) /\
                                    (real_lt:real->real->bool) (x:real)
                                    (x'':real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (x:real) =
                                    (real_of_num:num->real)0))
                      ==> (F:bool) [62]
                      proof
                        assume (real_lt:real->real->bool) (x':real)
                               (x'':real) [63];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real))
                               ((real_of_num:num->real)0) [64];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (y:real)
                               (z:real)) [65];
                        assume (real_lt:real->real->bool)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)))
                               ((real_of_num:num->real)0) [66];
                        assume (real_sub:real->real->real)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real)) [67];
                        assume (real_lt:real->real->bool) (x'':real)
                               (y:real) [68];
                        assume (real_lt:real->real->bool) (z:real)
                               (x'':real) [69];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real)) [70];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (z:real)
                               (x:real)) [71];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                               (p:(real)list)
                               (z:real))
                               ((poly:(real)list->real->real)
                               (p:(real)list)
                               (x:real))) [72];
                        !(x''':real).
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x''':real) =
                            (real_of_num:num->real)0
                            ==> (real_lt:real->real->bool) (x''':real)
                                (x'':real)
                            ==> (real_lt:real->real->bool) (x':real)
                                (x''':real)
                            ==> (F:bool) [73]
                        proof
                          let x''' be real;
                          assume (poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                 (x''':real) =
                                 (real_of_num:num->real)0 [74];
                          assume (real_lt:real->real->bool) (x''':real)
                                 (x'':real) [75];
                          assume (real_lt:real->real->bool) (x':real)
                                 (x''':real) [76];
                          (real_lt:real->real->bool) (x:real) (x':real) /\
                          (real_lt:real->real->bool) (x':real)
                          (x''':real) [77]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74;
                          ?(y:real).
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_lt:real->real->bool) (y:real)
                              (x''':real) [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,77;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,78;
                          (real_lt:real->real->bool) (x''':real)
                          (x'':real) /\
                          (real_lt:real->real->bool) (x'':real)
                          (y:real) [80]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74;
                          ?(y':real).
                              (real_lt:real->real->bool) (x''':real)
                              (y':real) /\
                              (real_lt:real->real->bool) (y':real)
                              (y:real) [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,80;
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,81;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,79,82;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real)
                          ==> (F:bool) [84]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,76,75,74,83,84;
                        ~(?(x:real).
                              (real_lt:real->real->bool) (x':real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (x'':real) /\
                              (poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                              (x:real) =
                              (real_of_num:num->real)0) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,72,71,70,69,68,67,66,65,64,63,85;
                      ((real_lt:real->real->bool) (x':real) (x'':real) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real)) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ((real_of_num:num->real)0)
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x'':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [86]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [real_gt]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,61,62;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x':real"; parse_term "x'':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_NEG))),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,61,86;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x' < x''")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,59,60;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real)) \/
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0)) [87]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,51,55;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,87;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) x'' < &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,50,88;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,45,46;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 - poly p z < &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,41,42;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (y:real) /\
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [89]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,36;
            ((real_lt:real->real->bool) (z:real) (y:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,89;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,35,34,90;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [91]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,33;
          ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real))) [92]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,91;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [93]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),8,7,6,5,4,3,10,14,13,12,19,92;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x' > &0")),8,7,6,5,4,3,10,14,13,12,19,21,93;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - poly p x > &0")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x':real).
            (real_lt:real->real->bool) (x:real) (x':real) /\
            (real_lt:real->real->bool) (x':real) (z:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [94]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (?(x':real).
                (real_lt:real->real->bool) (x:real) (x':real) /\
                (real_lt:real->real->bool) (x':real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (F:bool) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,94;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,95;
    (real_of_num:num->real)0 =
    (poly:(real)list->real->real) (p:(real)list) (z:real)
    ==> (F:bool) [96]
    proof
      assume (real_of_num:num->real)0 =
             (poly:(real)list->real->real) (p:(real)list) (z:real) [97];
      (poly:(real)list->real->real) (p:(real)list) (z:real) =
      (real_of_num:num->real)0
      ==> ((real_lt:real->real->bool) (z:real) (y:real)
           ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0
           ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
               (real_of_num:num->real)0
           ==> (!(z':real).
                    (real_lt:real->real->bool) (z:real) (z':real) /\
                    (real_lt:real->real->bool) (z':real) (y:real)
                    ==> ~((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (z':real) =
                          (real_of_num:num->real)0))
           ==> (F:bool))
      ==> (F:bool) [98]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0 [99];
        !(z':real).
            (real_lt:real->real->bool) (z':real) (y:real)
            ==> (real_lt:real->real->bool) (z:real) (z':real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [100]
        proof
          let z' be real;
          assume (real_lt:real->real->bool) (z':real) (y:real) [101];
          assume (real_lt:real->real->bool) (z:real) (z':real) [102];
          (real_lt:real->real->bool) (x:real) (z:real) /\
          (real_lt:real->real->bool) (z:real) (z':real) [103]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,99,102,101;
          ?(y:real).
              (real_lt:real->real->bool) (x:real) (y:real) /\
              (real_lt:real->real->bool) (y:real) (z':real) [104]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,99,102,101,103;
          (real_lt:real->real->bool) (x:real) (z':real) [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,99,102,101,104;
          (real_lt:real->real->bool) (x:real) (z':real) /\
          (real_lt:real->real->bool) (z':real) (y:real) [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,99,102,101,105;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,7,6,5,4,3,99,102,101,106;
        !(z':real).
            (real_lt:real->real->bool) (z:real) (z':real) /\
            (real_lt:real->real->bool) (z':real) (y:real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [107]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 STRIP_TAC),8,7,6,5,4,3,99,100;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,99,107;
      ((real_lt:real->real->bool) (z:real) (y:real)
       ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
           (real_of_num:num->real)0
       ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
           (real_of_num:num->real)0
       ==> (!(z':real).
                (real_lt:real->real->bool) (z:real) (z':real) /\
                (real_lt:real->real->bool) (z':real) (y:real)
                ==> ~((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (z':real) =
                      (real_of_num:num->real)0))
       ==> (F:bool))
      ==> (F:bool) [108]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),8,7,6,5,4,3,97,98;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "z:real"; parse_term "y:real"; parse_term "p:real list"]
     eq_eq_false_thm)),8,7,6,5,4,3,97,108;
    ~((real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
      (real_of_num:num->real)0 =
      (poly:(real)list->real->real) (p:(real)list) (z:real)) [109]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,9,96;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (z:real)) [110]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= y <=> (x < y \\/ (x = y))")]),8,7,6,5,4,3,109;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y <= x)")]),8,7,6,5,4,3,110;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let pos_zero_pos_thm = prove_by_refinement(
  `!x y p. x < y ==> poly p x > &0 ==> (poly p y = &0) ==>
     (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
     (!z. x < z /\ z < y ==> poly p z > &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:772:4:pos_zero_pos_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_gt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_of_num:num->real)0)
    ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
        (real_of_num:num->real)0
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_gt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
          (real_of_num:num->real)0
      ==> (real_gt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_gt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (poly:(real)list->real->real) (p:(real)list) (y:real) =
           (real_of_num:num->real)0 [6];
    assume (real_gt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (x:real))
           ((real_of_num:num->real)0) [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_gt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ==> (F:bool) [9]
    proof
      assume (real_gt:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real) (p:(real)list) (z:real)) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (z:real)
          ==> (real_lt:real->real->bool) (x:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
               ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (z:real) [13];
        assume (real_lt:real->real->bool) (x:real) (x':real) [14];
        (real_gt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (x:real))
        ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_gt:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)))
            ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((poly:(real)list->real->real) (p:(real)list) (x:real)))
        ((real_of_num:num->real)0)
        ==> (F:bool) [18]
        proof
          assume (real_lt:real->real->bool)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real)))
                 ((real_of_num:num->real)0) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((poly:(real)list->real->real) (p:(real)list) (x:real)))
              ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (z:real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [27]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_sub:real->real->real) (z:real) (x:real)) [28];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))
              ((real_of_num:num->real)0) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,28,29;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,24,23,28,30;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ==> (F:bool) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_ANTISYM]),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (z - x) * poly (poly_diff p) x'")),8,7,6,5,4,3,10,14,13,12,19,24,23,28,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,24,23,26,27;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real))
          ==> (F:bool) [33]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [34];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (z:real) (x:real)) [35];
            !(x'':real).
                (real_sub:real->real->real) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (y:real)
                ==> (real_lt:real->real->bool) (z:real) (x'':real)
                ==> (F:bool) [36]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real) (z:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [37];
              assume (real_lt:real->real->bool) (x'':real) (y:real) [38];
              assume (real_lt:real->real->bool) (z:real) (x'':real) [39];
              (real_gt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ==> (real_gt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [40]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37;
              (real_gt:real->real->bool)
              ((real_sub:real->real->real) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0) [41]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,40;
              (real_gt:real->real->bool)
              ((real_sub:real->real->real) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0)
              ==> (F:bool) [42]
              proof
                assume (real_gt:real->real->bool)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real)))
                       ((real_of_num:num->real)0) [43];
                (real_lt:real->real->bool) (z:real) (y:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real)) [44]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real)) [45]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,44;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real))
                ==> (F:bool) [46]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (y:real)
                         (z:real)) [47];
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_gt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38;
                  (real_gt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_gt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,48;
                  (real_gt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,49;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [51]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [52];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (y:real)
                           (z:real))
                           ((real_of_num:num->real)0) [53];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                        ((real_of_num:num->real)0)
                    ==> (F:bool) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,53,52,54;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (F:bool) [55]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [56];
                    (real_lt:real->real->bool) (x':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x'':real) [57]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56;
                    ?(y:real).
                        (real_lt:real->real->bool) (x':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x'':real) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,57;
                    (real_lt:real->real->bool) (x':real) (x'':real) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,58;
                    (real_lt:real->real->bool) (x':real) (x'':real)
                    ==> (F:bool) [60]
                    proof
                      assume (real_lt:real->real->bool) (x':real)
                             (x'':real) [61];
                      (real_lt:real->real->bool) (x':real) (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)))
                      ==> (real_sub:real->real->real)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                      ==> (real_lt:real->real->bool) (x'':real)
                          (y:real)
                      ==> (real_lt:real->real->bool) (z:real)
                          (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (z:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (x:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (x:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                      ==> (real_lt:real->real->bool) (x':real) (z:real)
                      ==> (real_lt:real->real->bool) (x:real) (x':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool) (z:real) (y:real)
                      ==> (real_lt:real->real->bool) (x:real) (z:real)
                      ==> (!(z:real).
                               (real_lt:real->real->bool) (x:real)
                               (z:real) /\
                               (real_lt:real->real->bool) (z:real)
                               (y:real)
                               ==> ~((poly:(real)list->real->real)
                                     ((poly_diff:(real)list->(real)list)
                                     (p:(real)list))
                                     (z:real) =
                                     (real_of_num:num->real)0))
                      ==> (poly:(real)list->real->real) (p:(real)list)
                          (y:real) =
                          (real_of_num:num->real)0
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (x:real))
                      ==> ((real_lt:real->real->bool) (x':real)
                           (x'':real) /\
                           (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x':real))
                           ((real_of_num:num->real)0) /\
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ==> (?(x:real).
                                    (real_lt:real->real->bool)
                                    (x':real)
                                    (x:real) /\
                                    (real_lt:real->real->bool) (x:real)
                                    (x'':real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (x:real) =
                                    (real_of_num:num->real)0))
                      ==> (F:bool) [62]
                      proof
                        assume (real_lt:real->real->bool) (x':real)
                               (x'':real) [63];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real)) [64];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (y:real)
                               (z:real)) [65];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))) [66];
                        assume (real_sub:real->real->real)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real)) [67];
                        assume (real_lt:real->real->bool) (x'':real)
                               (y:real) [68];
                        assume (real_lt:real->real->bool) (z:real)
                               (x'':real) [69];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real))
                               ((real_of_num:num->real)0) [70];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (z:real)
                               (x:real)) [71];
                        assume (real_lt:real->real->bool)
                               ((real_sub:real->real->real)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (x:real)))
                               ((real_of_num:num->real)0) [72];
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (x:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (z:real)
                               (x:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real)) [73];
                        assume (real_lt:real->real->bool) (x':real)
                               (z:real) [74];
                        assume (real_lt:real->real->bool) (x:real)
                               (x':real) [75];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))
                               ((real_of_num:num->real)0) [76];
                        assume (real_lt:real->real->bool) (z:real)
                               (y:real) [77];
                        assume (real_lt:real->real->bool) (x:real)
                               (z:real) [78];
                        assume !(z:real).
                                   (real_lt:real->real->bool) (x:real)
                                   (z:real) /\
                                   (real_lt:real->real->bool) (z:real)
                                   (y:real)
                                   ==> ~((poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (z:real) =
                                         (real_of_num:num->real)0) [79];
                        assume (poly:(real)list->real->real)
                               (p:(real)list)
                               (y:real) =
                               (real_of_num:num->real)0 [80];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                               (p:(real)list)
                               (x:real)) [81];
                        !(x''':real).
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x''':real) =
                            (real_of_num:num->real)0
                            ==> (real_lt:real->real->bool) (x''':real)
                                (x'':real)
                            ==> (real_lt:real->real->bool) (x':real)
                                (x''':real)
                            ==> (F:bool) [82]
                        proof
                          let x''' be real;
                          assume (poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                 (x''':real) =
                                 (real_of_num:num->real)0 [83];
                          assume (real_lt:real->real->bool) (x''':real)
                                 (x'':real) [84];
                          assume (real_lt:real->real->bool) (x':real)
                                 (x''':real) [85];
                          (real_lt:real->real->bool) (x:real) (x':real) /\
                          (real_lt:real->real->bool) (x':real)
                          (x''':real) [86]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83;
                          ?(y:real).
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_lt:real->real->bool) (y:real)
                              (x''':real) [87]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,86;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,87;
                          (real_lt:real->real->bool) (x''':real)
                          (x'':real) /\
                          (real_lt:real->real->bool) (x'':real)
                          (y:real) [89]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83;
                          ?(y':real).
                              (real_lt:real->real->bool) (x''':real)
                              (y':real) /\
                              (real_lt:real->real->bool) (y':real)
                              (y:real) [90]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,89;
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [91]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,90;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [92]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,88,91;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real)
                          ==> (F:bool) [93]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,85,84,83,92,93;
                        ~(?(x:real).
                              (real_lt:real->real->bool) (x':real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (x'':real) /\
                              (poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                              (x:real) =
                              (real_of_num:num->real)0) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,82;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,94;
                      ((real_lt:real->real->bool) (x':real) (x'':real) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real))
                       ((real_of_num:num->real)0) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x'':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [95]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [real_gt]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,61,62;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x':real"; parse_term "x'':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_POS))),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,61,95;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x' < x''")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,56,59,60;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0) \/
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))) [96]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,51,55;
                  (real_gt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) x'' > &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,47,50,97;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,43,45,46;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 - poly p z > &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,41,42;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (y:real) /\
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,36;
            ((real_lt:real->real->bool) (z:real) (y:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,98;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,35,34,99;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real)) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0)) [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,33;
          ~(real_lt:real->real->bool)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real)))
           ((real_of_num:num->real)0) [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,100;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),8,7,6,5,4,3,10,14,13,12,19,101;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x' < &0")),8,7,6,5,4,3,10,14,13,12,19,21,102;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - poly p x < &0")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x':real).
            (real_lt:real->real->bool) (x:real) (x':real) /\
            (real_lt:real->real->bool) (x':real) (z:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [103]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (?(x':real).
                (real_lt:real->real->bool) (x:real) (x':real) /\
                (real_lt:real->real->bool) (x':real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (F:bool) [104]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,103;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,104;
    (real_of_num:num->real)0 =
    (poly:(real)list->real->real) (p:(real)list) (z:real)
    ==> (F:bool) [105]
    proof
      assume (real_of_num:num->real)0 =
             (poly:(real)list->real->real) (p:(real)list) (z:real) [106];
      (poly:(real)list->real->real) (p:(real)list) (z:real) =
      (real_of_num:num->real)0
      ==> ((real_lt:real->real->bool) (z:real) (y:real)
           ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0
           ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
               (real_of_num:num->real)0
           ==> (!(z':real).
                    (real_lt:real->real->bool) (z:real) (z':real) /\
                    (real_lt:real->real->bool) (z':real) (y:real)
                    ==> ~((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (z':real) =
                          (real_of_num:num->real)0))
           ==> (F:bool))
      ==> (F:bool) [107]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0 [108];
        !(z':real).
            (real_lt:real->real->bool) (z':real) (y:real)
            ==> (real_lt:real->real->bool) (z:real) (z':real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [109]
        proof
          let z' be real;
          assume (real_lt:real->real->bool) (z':real) (y:real) [110];
          assume (real_lt:real->real->bool) (z:real) (z':real) [111];
          (real_lt:real->real->bool) (x:real) (z:real) /\
          (real_lt:real->real->bool) (z:real) (z':real) [112]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,108,111,110;
          ?(y:real).
              (real_lt:real->real->bool) (x:real) (y:real) /\
              (real_lt:real->real->bool) (y:real) (z':real) [113]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,108,111,110,112;
          (real_lt:real->real->bool) (x:real) (z':real) [114]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,108,111,110,113;
          (real_lt:real->real->bool) (x:real) (z':real) /\
          (real_lt:real->real->bool) (z':real) (y:real) [115]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,108,111,110,114;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,7,6,5,4,3,108,111,110,115;
        !(z':real).
            (real_lt:real->real->bool) (z:real) (z':real) /\
            (real_lt:real->real->bool) (z':real) (y:real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [116]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 STRIP_TAC),8,7,6,5,4,3,108,109;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,108,116;
      ((real_lt:real->real->bool) (z:real) (y:real)
       ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
           (real_of_num:num->real)0
       ==> (poly:(real)list->real->real) (p:(real)list) (y:real) =
           (real_of_num:num->real)0
       ==> (!(z':real).
                (real_lt:real->real->bool) (z:real) (z':real) /\
                (real_lt:real->real->bool) (z':real) (y:real)
                ==> ~((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (z':real) =
                      (real_of_num:num->real)0))
       ==> (F:bool))
      ==> (F:bool) [117]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),8,7,6,5,4,3,106,107;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "z:real"; parse_term "y:real"; parse_term "p:real list"]
     eq_eq_false_thm)),8,7,6,5,4,3,106,117;
    ~((real_gt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
      (real_of_num:num->real)0 =
      (poly:(real)list->real->real) (p:(real)list) (z:real)) [118]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,9,105;
    ~(real_ge:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (z:real)) [119]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x >= y <=> (x > y \\/ (x = y))")]),8,7,6,5,4,3,118;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x > y <=> ~(y >= x)")]),8,7,6,5,4,3,119;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let zero_neg_neg_thm = prove_by_refinement(
  `!x y p. x < y ==> (poly p x = &0) ==> (poly p y < &0) ==>
     (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
     (!z. x < z /\ z < y ==> poly p z < &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:861:4:zero_neg_neg_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0
    ==> (real_lt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (y:real))
        ((real_of_num:num->real)0)
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((real_of_num:num->real)0)
      ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
          (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((real_of_num:num->real)0) [6];
    assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0 [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ==> (F:bool) [9]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real) (p:(real)list) (z:real)) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (z:real)
          ==> (real_lt:real->real->bool) (x:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
               ((real_of_num:num->real)0) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (z:real) [13];
        assume (real_lt:real->real->bool) (x:real) (x':real) [14];
        (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0))
            ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0))
            ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((real_of_num:num->real)0))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ((real_of_num:num->real)0))
        ((real_of_num:num->real)0)
        ==> (F:bool) [18]
        proof
          assume (real_gt:real->real->bool)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                 ((real_of_num:num->real)0))
                 ((real_of_num:num->real)0) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_gt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0))
              ((real_of_num:num->real)0)
          ==> (real_gt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (z:real) (x:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (x:real) (z:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-8" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real))
            ==> (F:bool) [27]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_sub:real->real->real) (z:real) (x:real)) [28];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))
              ((real_of_num:num->real)0) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real) (z:real) (x:real))
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real)) /\
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))
              ((real_of_num:num->real)0) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,28,29;
              (real_gt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; real_gt; REAL_MUL_LT]),8,7,6,5,4,3,10,14,13,12,19,24,23,28,30;
              (real_gt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (z:real) (x:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ==> (F:bool) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_ANTISYM]),8,7,6,5,4,3,10,14,13,12,19,24,23,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 > (z - x) * poly (poly_diff p) x'")),8,7,6,5,4,3,10,14,13,12,19,24,23,28,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,24,23,26,27;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (z:real) (x:real))
          ==> (F:bool) [33]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [34];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (z:real) (x:real)) [35];
            !(x'':real).
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (y:real))
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (y:real)
                ==> (real_lt:real->real->bool) (z:real) (x'':real)
                ==> (F:bool) [36]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real)) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real) (z:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [37];
              assume (real_lt:real->real->bool) (x'':real) (y:real) [38];
              assume (real_lt:real->real->bool) (z:real) (x'':real) [39];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ==> (real_lt:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [40]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37;
              (real_lt:real->real->bool)
              ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((real_of_num:num->real)0)
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0) [41]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,40;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0) [42]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-13" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,41;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0)
              ==> (F:bool) [43]
              proof
                assume (real_lt:real->real->bool)
                       ((real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (y:real))
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real)))
                       ((real_of_num:num->real)0) [44];
                (real_lt:real->real->bool) (z:real) (y:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real)) [45]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real)) [46]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-11" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,45;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (y:real) (z:real))
                ==> (F:bool) [47]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (y:real)
                         (z:real)) [48];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38;
                  (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,49;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,50;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [52]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [53];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (y:real)
                           (z:real))
                           ((real_of_num:num->real)0) [54];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (y:real) (z:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                    ==> (F:bool) [55]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,54,53,55;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [56]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [57];
                    (real_lt:real->real->bool) (x':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x'':real) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57;
                    ?(y:real).
                        (real_lt:real->real->bool) (x':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x'':real) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57,58;
                    (real_lt:real->real->bool) (x':real) (x'':real) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57,59;
                    (real_lt:real->real->bool) (x':real) (x'':real)
                    ==> (F:bool) [61]
                    proof
                      assume (real_lt:real->real->bool) (x':real)
                             (x'':real) [62];
                      (real_lt:real->real->bool) (x':real) (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                      ==> (real_lt:real->real->bool)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                      ==> (real_lt:real->real->bool) (x'':real)
                          (y:real)
                      ==> (real_lt:real->real->bool) (z:real)
                          (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (z:real))
                          ((real_of_num:num->real)0))
                      ==> ((real_lt:real->real->bool) (x':real)
                           (x'':real) /\
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x':real)) /\
                           (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0)
                           ==> (?(x:real).
                                    (real_lt:real->real->bool)
                                    (x':real)
                                    (x:real) /\
                                    (real_lt:real->real->bool) (x:real)
                                    (x'':real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (x:real) =
                                    (real_of_num:num->real)0))
                      ==> (F:bool) [63]
                      proof
                        assume (real_lt:real->real->bool) (x':real)
                               (x'':real) [64];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real))
                               ((real_of_num:num->real)0) [65];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (y:real)
                               (z:real)) [66];
                        assume (real_lt:real->real->bool)
                               ((real_sub:real->real->real)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)))
                               ((real_of_num:num->real)0) [67];
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real)) [68];
                        assume (real_lt:real->real->bool) (x'':real)
                               (y:real) [69];
                        assume (real_lt:real->real->bool) (z:real)
                               (x'':real) [70];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real)) [71];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (z:real)
                               (x:real)) [72];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                               (p:(real)list)
                               (z:real))
                               ((real_of_num:num->real)0)) [73];
                        !(x''':real).
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x''':real) =
                            (real_of_num:num->real)0
                            ==> (real_lt:real->real->bool) (x''':real)
                                (x'':real)
                            ==> (real_lt:real->real->bool) (x':real)
                                (x''':real)
                            ==> (F:bool) [74]
                        proof
                          let x''' be real;
                          assume (poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                 (x''':real) =
                                 (real_of_num:num->real)0 [75];
                          assume (real_lt:real->real->bool) (x''':real)
                                 (x'':real) [76];
                          assume (real_lt:real->real->bool) (x':real)
                                 (x''':real) [77];
                          (real_lt:real->real->bool) (x:real) (x':real) /\
                          (real_lt:real->real->bool) (x':real)
                          (x''':real) [78]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75;
                          ?(y:real).
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_lt:real->real->bool) (y:real)
                              (x''':real) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,78;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,79;
                          (real_lt:real->real->bool) (x''':real)
                          (x'':real) /\
                          (real_lt:real->real->bool) (x'':real)
                          (y:real) [81]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75;
                          ?(y':real).
                              (real_lt:real->real->bool) (x''':real)
                              (y':real) /\
                              (real_lt:real->real->bool) (y':real)
                              (y:real) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,81;
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,82;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,80,83;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real)
                          ==> (F:bool) [85]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,77,76,75,84,85;
                        ~(?(x:real).
                              (real_lt:real->real->bool) (x':real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (x'':real) /\
                              (poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                              (x:real) =
                              (real_of_num:num->real)0) [86]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,74;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,73,72,71,70,69,68,67,66,65,64,86;
                      ((real_lt:real->real->bool) (x':real) (x'':real) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real)) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ((real_of_num:num->real)0)
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x'':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [real_gt]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57,62,63;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x':real"; parse_term "x'':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_NEG))),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57,62,87;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x' < x''")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,57,60,61;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (y:real) (z:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real)) \/
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0)) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,52,56;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [89]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt]),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,88;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) x'' < &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,48,51,89;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - z")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,44,46,47;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p y - poly p z < &0")),8,7,6,5,4,3,10,14,13,12,19,35,34,39,38,37,42,43;
            ~(?(x:real).
                  (real_lt:real->real->bool) (z:real) (x:real) /\
                  (real_lt:real->real->bool) (x:real) (y:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real)) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (y:real) (z:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x:real))) [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,35,34,36;
            ((real_lt:real->real->bool) (z:real) (y:real)
             ==> (?(x:real).
                      (real_lt:real->real->bool) (z:real) (x:real) /\
                      (real_lt:real->real->bool) (x:real) (y:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (y:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (y:real) (z:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))))
            ==> (F:bool) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,35,34,90;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,35,34,91;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (z:real) (x:real)) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [92]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,33;
          ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real))) [93]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,92;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (z:real) (x:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [94]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),8,7,6,5,4,3,10,14,13,12,19,93;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x' > &0")),8,7,6,5,4,3,10,14,13,12,19,21,94;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - &0 > &0")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x':real).
            (real_lt:real->real->bool) (x:real) (x':real) /\
            (real_lt:real->real->bool) (x':real) (z:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (z:real))
            ((real_of_num:num->real)0) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (z:real) (x:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (?(x':real).
                (real_lt:real->real->bool) (x:real) (x':real) /\
                (real_lt:real->real->bool) (x':real) (z:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((poly:(real)list->real->real) (p:(real)list) (x:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x':real))))
      ==> (F:bool) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,95;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,96;
    (real_of_num:num->real)0 =
    (poly:(real)list->real->real) (p:(real)list) (z:real)
    ==> (F:bool) [97]
    proof
      assume (real_of_num:num->real)0 =
             (poly:(real)list->real->real) (p:(real)list) (z:real) [98];
      (poly:(real)list->real->real) (p:(real)list) (z:real) =
      (real_of_num:num->real)0
      ==> ((real_lt:real->real->bool) (x:real) (z:real)
           ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0
           ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0
           ==> (!(z':real).
                    (real_lt:real->real->bool) (x:real) (z':real) /\
                    (real_lt:real->real->bool) (z':real) (z:real)
                    ==> ~((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (z':real) =
                          (real_of_num:num->real)0))
           ==> (F:bool))
      ==> (F:bool) [99]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0 [100];
        !(z':real).
            (real_lt:real->real->bool) (z':real) (z:real)
            ==> (real_lt:real->real->bool) (x:real) (z':real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [101]
        proof
          let z' be real;
          assume (real_lt:real->real->bool) (z':real) (z:real) [102];
          assume (real_lt:real->real->bool) (x:real) (z':real) [103];
          (real_lt:real->real->bool) (z':real) (z:real) /\
          (real_lt:real->real->bool) (z:real) (y:real) [104]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,100,103,102;
          ?(y':real).
              (real_lt:real->real->bool) (z':real) (y':real) /\
              (real_lt:real->real->bool) (y':real) (y:real) [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,100,103,102,104;
          (real_lt:real->real->bool) (z':real) (y:real) [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,100,103,102,105;
          (real_lt:real->real->bool) (x:real) (z':real) /\
          (real_lt:real->real->bool) (z':real) (y:real) [107]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,100,103,102,106;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,7,6,5,4,3,100,103,102,107;
        !(z':real).
            (real_lt:real->real->bool) (x:real) (z':real) /\
            (real_lt:real->real->bool) (z':real) (z:real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [108]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 STRIP_TAC),8,7,6,5,4,3,100,101;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,100,108;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
       ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
           (real_of_num:num->real)0
       ==> (!(z':real).
                (real_lt:real->real->bool) (x:real) (z':real) /\
                (real_lt:real->real->bool) (z':real) (z:real)
                ==> ~((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (z':real) =
                      (real_of_num:num->real)0))
       ==> (F:bool))
      ==> (F:bool) [109]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),8,7,6,5,4,3,98,99;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "x:real"; parse_term "z:real"; parse_term "p:real list"]
     eq_eq_false_thm)),8,7,6,5,4,3,98,109;
    ~((real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
      (real_of_num:num->real)0 =
      (poly:(real)list->real->real) (p:(real)list) (z:real)) [110]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,9,97;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (z:real)) [111]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= y <=> (x < y \\/ (x = y))")]),8,7,6,5,4,3,110;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x < y <=> ~(y <= x)")]),8,7,6,5,4,3,111;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let zero_pos_pos_thm = prove_by_refinement(
  `!x y p. x < y ==> (poly p x = &0) ==> (poly p y > &0) ==>
     (!z. x < z /\ z < y ==> ~(poly (poly_diff p) z = &0)) ==>
     (!z. x < z /\ z < y ==> poly p z > &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/inferisign_thms.ml:951:4:zero_pos_pos_thm:0", {miz|!(x:real) (y:real) (p:(real)list).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
        (real_of_num:num->real)0
    ==> (real_gt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (y:real))
        ((real_of_num:num->real)0)
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> ~((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (z:real) =
                   (real_of_num:num->real)0))
    ==> (!(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)
             ==> (real_gt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real) (z:real) (p:(real)list).
      (real_lt:real->real->bool) (z:real) (y:real)
      ==> (real_lt:real->real->bool) (x:real) (z:real)
      ==> (!(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0))
      ==> (real_gt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((real_of_num:num->real)0)
      ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
          (real_of_num:num->real)0
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_gt:real->real->bool)
          ((poly:(real)list->real->real) (p:(real)list) (z:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x y z be real;
    let p be (real)list;
    assume (real_lt:real->real->bool) (z:real) (y:real) [3];
    assume (real_lt:real->real->bool) (x:real) (z:real) [4];
    assume !(z:real).
               (real_lt:real->real->bool) (x:real) (z:real) /\
               (real_lt:real->real->bool) (z:real) (y:real)
               ==> ~((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                     (z:real) =
                     (real_of_num:num->real)0) [5];
    assume (real_gt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((real_of_num:num->real)0) [6];
    assume (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0 [7];
    assume (real_lt:real->real->bool) (x:real) (y:real) [8];
    (real_gt:real->real->bool) ((real_of_num:num->real)0)
    ((poly:(real)list->real->real) (p:(real)list) (z:real))
    ==> (F:bool) [9]
    proof
      assume (real_gt:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real) (p:(real)list) (z:real)) [10];
      !(x':real).
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (y:real) (z:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) (x':real) (y:real)
          ==> (real_lt:real->real->bool) (z:real) (x':real)
          ==> (F:bool) [11]
      proof
        let x' be real;
        assume (real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
               ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
               (real_mul:real->real->real)
               ((real_sub:real->real->real) (y:real) (z:real))
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x':real)) [12];
        assume (real_lt:real->real->bool) (x':real) (y:real) [13];
        assume (real_lt:real->real->bool) (z:real) (x':real) [14];
        (real_gt:real->real->bool) ((real_of_num:num->real)0)
        ((poly:(real)list->real->real) (p:(real)list) (z:real))
        ==> (real_gt:real->real->bool)
            ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((poly:(real)list->real->real) (p:(real)list) (z:real)))
            ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12;
        (real_gt:real->real->bool)
        ((poly:(real)list->real->real) (p:(real)list) (y:real))
        ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool)
            ((real_sub:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((poly:(real)list->real->real) (p:(real)list) (z:real)))
            ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),8,7,6,5,4,3,10,14,13,12,15;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (y:real))
        ((poly:(real)list->real->real) (p:(real)list) (z:real)))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),8,7,6,5,4,3,10,14,13,12,16;
        (real_gt:real->real->bool)
        ((real_sub:real->real->real)
         ((poly:(real)list->real->real) (p:(real)list) (y:real))
        ((poly:(real)list->real->real) (p:(real)list) (z:real)))
        ((real_of_num:num->real)0)
        ==> (F:bool) [18]
        proof
          assume (real_gt:real->real->bool)
                 ((real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                 ((poly:(real)list->real->real) (p:(real)list)
                 (z:real)))
                 ((real_of_num:num->real)0) [19];
          (real_sub:real->real->real)
          ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
          (real_mul:real->real->real)
          ((real_sub:real->real->real) (y:real) (z:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_gt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (y:real))
              ((poly:(real)list->real->real) (p:(real)list) (z:real)))
              ((real_of_num:num->real)0)
          ==> (real_gt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (y:real) (z:real))
              ((poly:(real)list->real->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list))
              (x':real)))
              ((real_of_num:num->real)0) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (y:real) (z:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,20;
          (real_lt:real->real->bool)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_sub:real->real->real) (y:real) (z:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [22]
          proof
            assume (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real))
                   ((real_of_num:num->real)0) [23];
            assume (real_lt:real->real->bool)
                   ((real_sub:real->real->real) (y:real) (z:real))
                   ((real_of_num:num->real)0) [24];
            (real_lt:real->real->bool) (z:real) (y:real)
            ==> (real_lt:real->real->bool)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((real_of_num:num->real)0)
            ==> (F:bool) [25]
              by MIZ3_HOL_CONTEXT ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23;
            (real_lt:real->real->bool)
            ((real_sub:real->real->real) (y:real) (z:real))
            ((real_of_num:num->real)0)
            ==> (F:bool) [26]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,25;
            (F:bool) [27]
              by MIZ3_HOL_BRANCHES ["Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),8,7,6,5,4,3,10,14,13,12,19,24,23,27;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (y:real) (z:real))
          ==> (F:bool) [28]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x':real)) [29];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_sub:real->real->real) (y:real) (z:real)) [30];
            !(x'':real).
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (z:real))
                ((real_of_num:num->real)0) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (z:real) (x:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x'':real))
                ==> (real_lt:real->real->bool) (x'':real) (z:real)
                ==> (real_lt:real->real->bool) (x:real) (x'':real)
                ==> (F:bool) [31]
            proof
              let x'' be real;
              assume (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (z:real))
                     ((real_of_num:num->real)0) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (z:real) (x:real))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x'':real)) [32];
              assume (real_lt:real->real->bool) (x'':real) (z:real) [33];
              assume (real_lt:real->real->bool) (x:real) (x'':real) [34];
              (real_gt:real->real->bool) ((real_of_num:num->real)0)
              ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ==> (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real))
                  ((real_of_num:num->real)0))
                  ((real_of_num:num->real)0) [35]
                by MIZ3_HOL_CONTEXT ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0))
              ((real_of_num:num->real)0) [36]
                by MIZ3_HOL_BRANCHES ["Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-9" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,35;
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((poly:(real)list->real->real) (p:(real)list) (z:real))
              ((real_of_num:num->real)0))
              ((real_of_num:num->real)0)
              ==> (F:bool) [37]
              proof
                assume (real_lt:real->real->bool)
                       ((real_sub:real->real->real)
                        ((poly:(real)list->real->real) (p:(real)list)
                        (z:real))
                       ((real_of_num:num->real)0))
                       ((real_of_num:num->real)0) [38];
                (real_lt:real->real->bool) (x:real) (z:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real)) [39]
                  by MIZ3_HOL_CONTEXT ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real)) [40]
                  by MIZ3_HOL_BRANCHES ["Z-16"; "Z-15"; "Z-14"; "Z-13"; "Z-12"; "Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-12" MP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,39;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) (z:real) (x:real))
                ==> (F:bool) [41]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_sub:real->real->real) (z:real)
                         (x:real)) [42];
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (z:real))
                      ((real_of_num:num->real)0))
                      ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [43]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33;
                  (real_lt:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (z:real))
                  ((real_of_num:num->real)0))
                  ((real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x'':real)))
                      ((real_of_num:num->real)0) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,43;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0) [45]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,44;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ==> (real_lt:real->real->bool)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((real_of_num:num->real)0)
                  ==> (F:bool) [46]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real)) [47];
                    assume (real_lt:real->real->bool)
                           ((real_sub:real->real->real) (z:real)
                           (x:real))
                           ((real_of_num:num->real)0) [48];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ==> (real_lt:real->real->bool)
                        ((real_sub:real->real->real) (z:real) (x:real))
                        ((real_of_num:num->real)0)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x'':real))
                    ==> (F:bool) [49]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 3 (POP_ASSUM MP_TAC)),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,48,47,49;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [50]
                  proof
                    assume (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) [51];
                    (real_lt:real->real->bool) (x'':real) (z:real) /\
                    (real_lt:real->real->bool) (z:real) (x':real) [52]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51;
                    ?(y:real).
                        (real_lt:real->real->bool) (x'':real) (y:real) /\
                        (real_lt:real->real->bool) (y:real) (x':real) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51,52;
                    (real_lt:real->real->bool) (x'':real) (x':real) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51,53;
                    (real_lt:real->real->bool) (x'':real) (x':real)
                    ==> (F:bool) [55]
                    proof
                      assume (real_lt:real->real->bool) (x'':real)
                             (x':real) [56];
                      (real_lt:real->real->bool) (x'':real) (x':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                      ==> (real_lt:real->real->bool)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (z:real))
                          ((real_of_num:num->real)0))
                          ((real_of_num:num->real)0)
                      ==> (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((real_of_num:num->real)0) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (z:real)
                          (x:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x'':real))
                      ==> (real_lt:real->real->bool) (x'':real)
                          (z:real)
                      ==> (real_lt:real->real->bool) (x:real)
                          (x'':real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_sub:real->real->real)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)))
                      ==> (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real)) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          (z:real))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x':real))
                      ==> (real_lt:real->real->bool) (x':real) (y:real)
                      ==> (real_lt:real->real->bool) (z:real) (x':real)
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (z:real))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool) (z:real) (y:real)
                      ==> (real_lt:real->real->bool) (x:real) (z:real)
                      ==> (!(z:real).
                               (real_lt:real->real->bool) (x:real)
                               (z:real) /\
                               (real_lt:real->real->bool) (z:real)
                               (y:real)
                               ==> ~((poly:(real)list->real->real)
                                     ((poly_diff:(real)list->(real)list)
                                     (p:(real)list))
                                     (z:real) =
                                     (real_of_num:num->real)0))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                      ==> ((real_lt:real->real->bool) (x'':real)
                           (x':real) /\
                           (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x'':real))
                           ((real_of_num:num->real)0) /\
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                           (x':real))
                           ==> (?(x:real).
                                    (real_lt:real->real->bool)
                                    (x'':real)
                                    (x:real) /\
                                    (real_lt:real->real->bool) (x:real)
                                    (x':real) /\
                                    (poly:(real)list->real->real)
                                    ((poly_diff:(real)list->(real)list)
                                    (p:(real)list))
                                    (x:real) =
                                    (real_of_num:num->real)0))
                      ==> (F:bool) [57]
                      proof
                        assume (real_lt:real->real->bool) (x'':real)
                               (x':real) [58];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real))
                               ((real_of_num:num->real)0) [59];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (z:real)
                               (x:real)) [60];
                        assume (real_lt:real->real->bool)
                               ((real_sub:real->real->real)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (z:real))
                               ((real_of_num:num->real)0))
                               ((real_of_num:num->real)0) [61];
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))
                               ((real_of_num:num->real)0) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (z:real)
                               (x:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x'':real)) [62];
                        assume (real_lt:real->real->bool) (x'':real)
                               (z:real) [63];
                        assume (real_lt:real->real->bool) (x:real)
                               (x'':real) [64];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real)) [65];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real) (y:real)
                               (z:real)) [66];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_sub:real->real->real)
                                ((poly:(real)list->real->real)
                                 (p:(real)list)
                                (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))) [67];
                        assume (real_sub:real->real->real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (y:real))
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real)) =
                               (real_mul:real->real->real)
                               ((real_sub:real->real->real) (y:real)
                               (z:real))
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x':real)) [68];
                        assume (real_lt:real->real->bool) (x':real)
                               (y:real) [69];
                        assume (real_lt:real->real->bool) (z:real)
                               (x':real) [70];
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (z:real))
                               ((real_of_num:num->real)0) [71];
                        assume (real_lt:real->real->bool) (z:real)
                               (y:real) [72];
                        assume (real_lt:real->real->bool) (x:real)
                               (z:real) [73];
                        assume !(z:real).
                                   (real_lt:real->real->bool) (x:real)
                                   (z:real) /\
                                   (real_lt:real->real->bool) (z:real)
                                   (y:real)
                                   ==> ~((poly:(real)list->real->real)
                                         ((poly_diff:(real)list->(real)list)
                                         (p:(real)list))
                                         (z:real) =
                                         (real_of_num:num->real)0) [74];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                               (p:(real)list)
                               (y:real)) [75];
                        !(x''':real).
                            (poly:(real)list->real->real)
                            ((poly_diff:(real)list->(real)list)
                            (p:(real)list))
                            (x''':real) =
                            (real_of_num:num->real)0
                            ==> (real_lt:real->real->bool) (x''':real)
                                (x':real)
                            ==> (real_lt:real->real->bool) (x'':real)
                                (x''':real)
                            ==> (F:bool) [76]
                        proof
                          let x''' be real;
                          assume (poly:(real)list->real->real)
                                 ((poly_diff:(real)list->(real)list)
                                 (p:(real)list))
                                 (x''':real) =
                                 (real_of_num:num->real)0 [77];
                          assume (real_lt:real->real->bool) (x''':real)
                                 (x':real) [78];
                          assume (real_lt:real->real->bool) (x'':real)
                                 (x''':real) [79];
                          (real_lt:real->real->bool) (x:real)
                          (x'':real) /\
                          (real_lt:real->real->bool) (x'':real)
                          (x''':real) [80]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77;
                          ?(y:real).
                              (real_lt:real->real->bool) (x:real)
                              (y:real) /\
                              (real_lt:real->real->bool) (y:real)
                              (x''':real) [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x''")),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,80;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,81;
                          (real_lt:real->real->bool) (x''':real)
                          (x':real) /\
                          (real_lt:real->real->bool) (x':real) (y:real) [83]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77;
                          ?(y':real).
                              (real_lt:real->real->bool) (x''':real)
                              (y':real) /\
                              (real_lt:real->real->bool) (y':real)
                              (y:real) [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x'")),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,83;
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [85]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,84;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real) [86]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,82,85;
                          (real_lt:real->real->bool) (x:real)
                          (x''':real) /\
                          (real_lt:real->real->bool) (x''':real)
                          (y:real)
                          ==> (F:bool) [87]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x < x''' /\\  x''' < y")),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,79,78,77,86,87;
                        ~(?(x:real).
                              (real_lt:real->real->bool) (x'':real)
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (x':real) /\
                              (poly:(real)list->real->real)
                              ((poly_diff:(real)list->(real)list)
                              (p:(real)list))
                              (x:real) =
                              (real_of_num:num->real)0) [88]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,76;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,88;
                      ((real_lt:real->real->bool) (x'':real) (x':real) /\
                       (real_lt:real->real->bool)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x'':real))
                       ((real_of_num:num->real)0) /\
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real)
                        ((poly_diff:(real)list->(real)list)
                        (p:(real)list))
                       (x':real))
                       ==> (?(x:real).
                                (real_lt:real->real->bool) (x'':real)
                                (x:real) /\
                                (real_lt:real->real->bool) (x:real)
                                (x':real) /\
                                (poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                                (x:real) =
                                (real_of_num:num->real)0))
                      ==> (F:bool) [89]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [real_gt]),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51,56,57;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "poly_diff p"; parse_term "x'':real"; parse_term "x':real"]
     (REWRITE_RULE [real_gt] POLY_IVT_POS))),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51,56,89;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "x'' < x'")),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,51,54,55;
                  ~((real_lt:real->real->bool)
                    ((real_sub:real->real->real) (z:real) (x:real))
                    ((real_of_num:num->real)0) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real)) \/
                    (real_lt:real->real->bool)
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x'':real))
                    ((real_of_num:num->real)0)) [90]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,46,50;
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x'':real)))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [91]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt]),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,90;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(z - x) * poly (poly_diff p) x'' < &0")),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,42,45,91;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < z - x")),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,38,40,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p z - &0 < &0")),8,7,6,5,4,3,10,14,13,12,19,30,29,34,33,32,36,37;
            ~(?(x':real).
                  (real_lt:real->real->bool) (x:real) (x':real) /\
                  (real_lt:real->real->bool) (x':real) (z:real) /\
                  (real_sub:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (z:real))
                  ((real_of_num:num->real)0) =
                  (real_mul:real->real->real)
                  ((real_sub:real->real->real) (z:real) (x:real))
                  ((poly:(real)list->real->real)
                   ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (x':real))) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,30,29,31;
            ((real_lt:real->real->bool) (x:real) (z:real)
             ==> (?(x':real).
                      (real_lt:real->real->bool) (x:real) (x':real) /\
                      (real_lt:real->real->bool) (x':real) (z:real) /\
                      (real_sub:real->real->real)
                      ((poly:(real)list->real->real) (p:(real)list)
                      (z:real))
                      ((poly:(real)list->real->real) (p:(real)list)
                      (x:real)) =
                      (real_mul:real->real->real)
                      ((real_sub:real->real->real) (z:real) (x:real))
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x':real))))
            ==> (F:bool) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,14,13,12,19,30,29,92;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "x:real"; parse_term "z:real"]
     POLY_MVT)),8,7,6,5,4,3,10,14,13,12,19,30,29,93;
          ~((real_lt:real->real->bool)
            ((real_sub:real->real->real) (y:real) (z:real))
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))
            ((real_of_num:num->real)0) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real) (y:real) (z:real)) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x':real))) [94]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,6,5,4,3,10,14,13,12,19,22,28;
          ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (y:real) (z:real))
           ((poly:(real)list->real->real)
            ((poly_diff:(real)list->(real)list) (p:(real)list))
           (x':real))) [95]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT]),8,7,6,5,4,3,10,14,13,12,19,94;
          (real_gt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (y:real) (z:real))
          ((poly:(real)list->real->real)
           ((poly_diff:(real)list->(real)list) (p:(real)list))
          (x':real)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_gt]),8,7,6,5,4,3,10,14,13,12,19,95;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - z) * poly (poly_diff p) x' > &0")),8,7,6,5,4,3,10,14,13,12,19,21,96;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p y - poly p z > &0")),8,7,6,5,4,3,10,14,13,12,17,18;
      ~(?(x:real).
            (real_lt:real->real->bool) (z:real) (x:real) /\
            (real_lt:real->real->bool) (x:real) (y:real) /\
            (real_sub:real->real->real)
            ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
            (real_mul:real->real->real)
            ((real_sub:real->real->real) (y:real) (z:real))
            ((poly:(real)list->real->real)
             ((poly_diff:(real)list->(real)list) (p:(real)list))
            (x:real))) [97]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,7,6,5,4,3,10,11;
      ((real_lt:real->real->bool) (z:real) (y:real)
       ==> (?(x:real).
                (real_lt:real->real->bool) (z:real) (x:real) /\
                (real_lt:real->real->bool) (x:real) (y:real) /\
                (real_sub:real->real->real)
                ((poly:(real)list->real->real) (p:(real)list) (y:real))
                ((poly:(real)list->real->real) (p:(real)list) (z:real)) =
                (real_mul:real->real->real)
                ((real_sub:real->real->real) (y:real) (z:real))
                ((poly:(real)list->real->real)
                 ((poly_diff:(real)list->(real)list) (p:(real)list))
                (x:real))))
      ==> (F:bool) [98]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,97;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:real list"; parse_term "z:real"; parse_term "y:real"]
     POLY_MVT)),8,7,6,5,4,3,10,98;
    (real_of_num:num->real)0 =
    (poly:(real)list->real->real) (p:(real)list) (z:real)
    ==> (F:bool) [99]
    proof
      assume (real_of_num:num->real)0 =
             (poly:(real)list->real->real) (p:(real)list) (z:real) [100];
      (poly:(real)list->real->real) (p:(real)list) (z:real) =
      (real_of_num:num->real)0
      ==> ((real_lt:real->real->bool) (x:real) (z:real)
           ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
               (real_of_num:num->real)0
           ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0
           ==> (!(z':real).
                    (real_lt:real->real->bool) (x:real) (z':real) /\
                    (real_lt:real->real->bool) (z':real) (z:real)
                    ==> ~((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                          (z':real) =
                          (real_of_num:num->real)0))
           ==> (F:bool))
      ==> (F:bool) [101]
      proof
        assume (poly:(real)list->real->real) (p:(real)list) (z:real) =
               (real_of_num:num->real)0 [102];
        !(z':real).
            (real_lt:real->real->bool) (z':real) (z:real)
            ==> (real_lt:real->real->bool) (x:real) (z':real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [103]
        proof
          let z' be real;
          assume (real_lt:real->real->bool) (z':real) (z:real) [104];
          assume (real_lt:real->real->bool) (x:real) (z':real) [105];
          (real_lt:real->real->bool) (z':real) (z:real) /\
          (real_lt:real->real->bool) (z:real) (y:real) [106]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3,102,105,104;
          ?(y':real).
              (real_lt:real->real->bool) (z':real) (y':real) /\
              (real_lt:real->real->bool) (y':real) (y:real) [107]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z")),8,7,6,5,4,3,102,105,104,106;
          (real_lt:real->real->bool) (z':real) (y:real) [108]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_TRANS),8,7,6,5,4,3,102,105,104,107;
          (real_lt:real->real->bool) (x:real) (z':real) /\
          (real_lt:real->real->bool) (z':real) (y:real) [109]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,102,105,104,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,7,6,5,4,3,102,105,104,109;
        !(z':real).
            (real_lt:real->real->bool) (x:real) (z':real) /\
            (real_lt:real->real->bool) (z':real) (z:real)
            ==> ~((poly:(real)list->real->real)
                  ((poly_diff:(real)list->(real)list) (p:(real)list))
                  (z':real) =
                  (real_of_num:num->real)0) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT_N 2 STRIP_TAC),8,7,6,5,4,3,102,103;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,102,110;
      ((real_lt:real->real->bool) (x:real) (z:real)
       ==> (poly:(real)list->real->real) (p:(real)list) (x:real) =
           (real_of_num:num->real)0
       ==> (poly:(real)list->real->real) (p:(real)list) (z:real) =
           (real_of_num:num->real)0
       ==> (!(z':real).
                (real_lt:real->real->bool) (x:real) (z':real) /\
                (real_lt:real->real->bool) (z':real) (z:real)
                ==> ~((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                      (z':real) =
                      (real_of_num:num->real)0))
       ==> (F:bool))
      ==> (F:bool) [111]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ASSUME_TAC GSYM)),8,7,6,5,4,3,100,101;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "x:real"; parse_term "z:real"; parse_term "p:real list"]
     eq_eq_false_thm)),8,7,6,5,4,3,100,111;
    ~((real_gt:real->real->bool) ((real_of_num:num->real)0)
      ((poly:(real)list->real->real) (p:(real)list) (z:real)) \/
      (real_of_num:num->real)0 =
      (poly:(real)list->real->real) (p:(real)list) (z:real)) [112]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,7,6,5,4,3,9,99;
    ~(real_ge:real->real->bool) ((real_of_num:num->real)0)
     ((poly:(real)list->real->real) (p:(real)list) (z:real)) [113]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x >= y <=> (x > y \\/ (x = y))")]),8,7,6,5,4,3,112;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x > y <=> ~(y >= x)")]),8,7,6,5,4,3,113;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

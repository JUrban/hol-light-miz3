(* ========================================================================= *)
(* Theory of real numbers.                                                   *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "lists.ml";;

(* ------------------------------------------------------------------------- *)
(* The main infix overloaded operations                                      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("++",(16,"right"));;
parse_as_infix("**",(20,"right"));;
parse_as_infix("<<=",(12,"right"));;
parse_as_infix("===",(10,"right"));;

parse_as_infix ("treal_mul",(20,"right"));;
parse_as_infix ("treal_add",(16,"right"));;
parse_as_infix ("treal_le",(12,"right"));;
parse_as_infix ("treal_eq",(10,"right"));;

make_overloadable "+" `:A->A->A`;;
make_overloadable "-" `:A->A->A`;;
make_overloadable "*" `:A->A->A`;;
make_overloadable "/" `:A->A->A`;;
make_overloadable "<" `:A->A->bool`;;
make_overloadable "<=" `:A->A->bool`;;
make_overloadable ">" `:A->A->bool`;;
make_overloadable ">=" `:A->A->bool`;;
make_overloadable "--" `:A->A`;;
make_overloadable "pow" `:A->num->A`;;
make_overloadable "inv" `:A->A`;;
make_overloadable "abs" `:A->A`;;
make_overloadable "max" `:A->A->A`;;
make_overloadable "min" `:A->A->A`;;
make_overloadable "&" `:num->A`;;

do_list overload_interface
 ["+",`(+):num->num->num`; "-",`(-):num->num->num`;
  "*",`(*):num->num->num`; "<",`(<):num->num->bool`;
  "<=",`(<=):num->num->bool`; ">",`(>):num->num->bool`;
  ">=",`(>=):num->num->bool`];;

let prioritize_num() = prioritize_overload(mk_type("num",[]));;

(* ------------------------------------------------------------------------- *)
(* Absolute distance function on the naturals.                               *)
(* ------------------------------------------------------------------------- *)

let dist = new_definition
  `dist(m,n) = (m - n) + (n - m)`;;

(* ------------------------------------------------------------------------- *)
(* Some easy theorems.                                                       *)
(* ------------------------------------------------------------------------- *)

let DIST_REFL = Miz3_inline.prove
 (`!n. dist(n,n) = 0`,
  ("@binding:realax.ml:61:4:DIST_REFL:0", {miz|!(n:num). (dist:num#num->num) ((n:num),(n:num)) = 0 [1] by REWRITE_TAC [dist; SUB_REFL; ADD_CLAUSES];
|miz}));;

let DIST_LZERO = Miz3_inline.prove
 (`!n. dist(0,n) = n`,
  ("@binding:realax.ml:65:4:DIST_LZERO:0", {miz|!(n:num). (dist:num#num->num) (0,(n:num)) = (n:num) [1] by REWRITE_TAC [dist; SUB_0; ADD_CLAUSES];
|miz}));;

let DIST_RZERO = Miz3_inline.prove
 (`!n. dist(n,0) = n`,
  ("@binding:realax.ml:69:4:DIST_RZERO:0", {miz|!(n:num). (dist:num#num->num) ((n:num),0) = (n:num) [1] by REWRITE_TAC [dist; SUB_0; ADD_CLAUSES];
|miz}));;

let DIST_SYM = Miz3_inline.prove
 (`!m n. dist(m,n) = dist(n,m)`,
  ("@binding:realax.ml:73:4:DIST_SYM:0", {miz|!(m:num) (n:num).
    (dist:num#num->num) ((m:num),(n:num)) =
    (dist:num#num->num) ((n:num),(m:num)) [1]
proof
  !(m:num) (n:num).
      (m:num) - (n:num) + (n:num) - (m:num) =
      (n:num) - (m:num) + (m:num) - (n:num) [2]
    by MATCH_ACCEPT_TAC ADD_SYM;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [dist]),2;
|miz}));;

let DIST_LADD = Miz3_inline.prove
 (`!m p n. dist(m + n,m + p) = dist(n,p)`,
  ("@binding:realax.ml:77:4:DIST_LADD:0", {miz|!(m:num) (p:num) (n:num).
    (dist:num#num->num) ((m:num) + (n:num),(m:num) + (p:num)) =
    (dist:num#num->num) ((n:num),(p:num)) [1] by REWRITE_TAC [dist; SUB_ADD_LCANCEL];
|miz}));;

let DIST_RADD = Miz3_inline.prove
 (`!m p n. dist(m + p,n + p) = dist(m,n)`,
  ("@binding:realax.ml:81:4:DIST_RADD:0", {miz|!(m:num) (p:num) (n:num).
    (dist:num#num->num) ((m:num) + (p:num),(n:num) + (p:num)) =
    (dist:num#num->num) ((m:num),(n:num)) [1] by REWRITE_TAC [dist; SUB_ADD_RCANCEL];
|miz}));;

let DIST_LADD_0 = Miz3_inline.prove
 (`!m n. dist(m + n,m) = n`,
  ("@binding:realax.ml:85:4:DIST_LADD_0:0", {miz|!(m:num) (n:num).
    (dist:num#num->num) ((m:num) + (n:num),(m:num)) = (n:num) [1] by REWRITE_TAC [dist; ADD_SUB2; ADD_SUBR2; ADD_CLAUSES];
|miz}));;

let DIST_RADD_0 = Miz3_inline.prove
 (`!m n. dist(m,m + n) = n`,
  ("@binding:realax.ml:89:4:DIST_RADD_0:0", {miz|!(m:num) (n:num).
    (dist:num#num->num) ((m:num),(m:num) + (n:num)) = (n:num) [1]
proof
  !(m:num) (n:num).
      (dist:num#num->num) ((m:num) + (n:num),(m:num)) = (n:num) [2]
    by MATCH_ACCEPT_TAC DIST_LADD_0;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [DIST_SYM]),2;
|miz}));;

let DIST_LMUL = Miz3_inline.prove
 (`!m n p. m * dist(n,p) = dist(m * n,m * p)`,
  ("@binding:realax.ml:93:4:DIST_LMUL:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) * (dist:num#num->num) ((n:num),(p:num)) =
    (dist:num#num->num) ((m:num) * (n:num),(m:num) * (p:num)) [1] by REWRITE_TAC [dist; LEFT_ADD_DISTRIB; LEFT_SUB_DISTRIB];
|miz}));;

let DIST_RMUL = Miz3_inline.prove
 (`!m n p. dist(m,n) * p = dist(m * p,n * p)`,
  ("@binding:realax.ml:97:4:DIST_RMUL:0", {miz|!(m:num) (n:num) (p:num).
    (dist:num#num->num) ((m:num),(n:num)) * (p:num) =
    (dist:num#num->num) ((m:num) * (p:num),(n:num) * (p:num)) [1] by REWRITE_TAC [dist; RIGHT_ADD_DISTRIB; RIGHT_SUB_DISTRIB];
|miz}));;

let DIST_EQ_0 = Miz3_inline.prove
 (`!m n. (dist(m,n) = 0) <=> (m = n)`,
  ("@binding:realax.ml:101:4:DIST_EQ_0:0", {miz|!(m:num) (n:num).
    ((dist:num#num->num) ((m:num),(n:num)) = 0) = (m:num) = (n:num) [1] by REWRITE_TAC [dist; ADD_EQ_0; SUB_EQ_0; LE_ANTISYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Simplifying theorem about the distance operation.                         *)
(* ------------------------------------------------------------------------- *)

let DIST_ELIM_THM = Miz3_inline.prove
 (`P(dist(x,y)) <=> !d. ((x = y + d) ==> P(d)) /\ ((y = x + d) ==> P(d))`,
  ("@binding:realax.ml:109:4:DIST_ELIM_THM:0", {miz|parameter y x be num;
parameter P be num->bool;
(P:num->bool) ((dist:num#num->num) ((x:num),(y:num))) =
(!(d:num).
     ((x:num) = (y:num) + (d:num) ==> (P:num->bool) (d:num)) /\
     ((y:num) = (x:num) + (d:num) ==> (P:num->bool) (d:num))) [1]
proof
  (x:num) <= (y:num)
  ==> (P:num->bool) ((dist:num#num->num) ((x:num),(y:num))) =
      (!(d:num).
           ((x:num) = (y:num) + (d:num) ==> (P:num->bool) (d:num)) /\
           ((y:num) = (x:num) + (d:num) ==> (P:num->bool) (d:num))) [2]
  proof
    assume (x:num) <= (y:num) [3];
    !(e:num).
        (P:num->bool) ((dist:num#num->num) ((x:num),(x:num) + (e:num))) =
        (!(d:num).
             ((x:num) = ((x:num) + (e:num)) + (d:num)
              ==> (P:num->bool) (d:num)) /\
             ((x:num) + (e:num) = (x:num) + (d:num)
              ==> (P:num->bool) (d:num))) [4]
    proof
      let e be num;
      (e:num) = 0
      ==> (P:num->bool) (e:num) =
          (!(d:num).
               ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num)) /\
               ((d:num) = (e:num) ==> (P:num->bool) (d:num))) [5]
      proof
        assume (e:num) = 0 [6];
        !(d:num).
            (d:num) = 0 ==> (P:num->bool) 0 ==> (P:num->bool) (d:num) [7]
        proof
          let d be num;
          assume (d:num) = 0 [8];
          assume (P:num->bool) 0 [9];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,9,8;
        (P:num->bool) 0
        ==> (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num)) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),6,7;
        (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num))
        ==> (P:num->bool) 0 [11]
        proof
          assume !(d:num). (d:num) = 0 ==> (P:num->bool) (d:num) [12];
          0 = 0 [13]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,12;
          (P:num->bool) 0 [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,12,13;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,12,14;
        (P:num->bool) 0 =
        (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num)) [15]
          by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,10,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,15;
      ~((e:num) = 0)
      ==> (P:num->bool) (e:num) =
          (!(d:num).
               ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num)) /\
               ((d:num) = (e:num) ==> (P:num->bool) (d:num))) [16]
      proof
        assume ~((e:num) = 0) [17];
        !(d:num).
            (d:num) = (e:num)
            ==> (P:num->bool) (e:num)
            ==> (P:num->bool) (d:num) [18]
        proof
          let d be num;
          assume (d:num) = (e:num) [19];
          assume (P:num->bool) (e:num) [20];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),17,20,19;
        (P:num->bool) (e:num)
        ==> (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num)) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),17,18;
        (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num))
        ==> (P:num->bool) (e:num) [22]
        proof
          assume !(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num) [23];
          (e:num) = (e:num) [24]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),17,23;
          (P:num->bool) (e:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),17,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),17,23,25;
        (P:num->bool) (e:num) =
        (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num)) [26]
          by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),17,21,22;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),17,26;
      (P:num->bool) (e:num) =
      (!(d:num).
           ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num)) /\
           ((d:num) = (e:num) ==> (P:num->bool) (d:num))) [27]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "e = 0")),5,16;
      (P:num->bool) (e:num) =
      (!(d:num).
           (((x:num) + (e:num)) + (d:num) = (x:num)
            ==> (P:num->bool) (d:num)) /\
           ((d:num) = (e:num) ==> (P:num->bool) (d:num))) [28]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; EQ_ADD_LCANCEL_0; ADD_EQ_0]),27;
      (P:num->bool) (e:num) =
      (!(d:num).
           ((x:num) = ((x:num) + (e:num)) + (d:num)
            ==> (P:num->bool) (d:num)) /\
           ((e:num) = (d:num) ==> (P:num->bool) (d:num))) [29]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ]),28;
      (P:num->bool) (0 + (e:num)) =
      (!(d:num).
           ((x:num) = ((x:num) + (e:num)) + (d:num)
            ==> (P:num->bool) (d:num)) /\
           ((x:num) + (e:num) = (x:num) + (d:num)
            ==> (P:num->bool) (d:num))) [30]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; EQ_ADD_LCANCEL]),29;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [dist; ADD_SUB; ADD_SUB2; ADD_SUBR; ADD_SUBR2]),30;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "e:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),3,4;
  (y:num) <= (x:num)
  ==> (P:num->bool) ((dist:num#num->num) ((x:num),(y:num))) =
      (!(d:num).
           ((x:num) = (y:num) + (d:num) ==> (P:num->bool) (d:num)) /\
           ((y:num) = (x:num) + (d:num) ==> (P:num->bool) (d:num))) [31]
  proof
    assume (y:num) <= (x:num) [32];
    !(e:num).
        (P:num->bool) ((dist:num#num->num) ((y:num) + (e:num),(y:num))) =
        (!(d:num).
             ((y:num) + (e:num) = (y:num) + (d:num)
              ==> (P:num->bool) (d:num)) /\
             ((y:num) = ((y:num) + (e:num)) + (d:num)
              ==> (P:num->bool) (d:num))) [33]
    proof
      let e be num;
      (e:num) = 0
      ==> (P:num->bool) (e:num) =
          (!(d:num).
               ((d:num) = (e:num) ==> (P:num->bool) (d:num)) /\
               ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num))) [34]
      proof
        assume (e:num) = 0 [35];
        !(d:num).
            (d:num) = 0 ==> (P:num->bool) 0 ==> (P:num->bool) (d:num) [36]
        proof
          let d be num;
          assume (d:num) = 0 [37];
          assume (P:num->bool) 0 [38];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),35,38,37;
        (P:num->bool) 0
        ==> (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num)) [39]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),35,36;
        (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num))
        ==> (P:num->bool) 0 [40]
        proof
          assume !(d:num). (d:num) = 0 ==> (P:num->bool) (d:num) [41];
          0 = 0 [42]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),35,41;
          (P:num->bool) 0 [43]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),35,41,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),35,41,43;
        (P:num->bool) 0 =
        (!(d:num). (d:num) = 0 ==> (P:num->bool) (d:num)) [44]
          by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),35,39,40;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),35,44;
      ~((e:num) = 0)
      ==> (P:num->bool) (e:num) =
          (!(d:num).
               ((d:num) = (e:num) ==> (P:num->bool) (d:num)) /\
               ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num))) [45]
      proof
        assume ~((e:num) = 0) [46];
        !(d:num).
            (d:num) = (e:num)
            ==> (P:num->bool) (e:num)
            ==> (P:num->bool) (d:num) [47]
        proof
          let d be num;
          assume (d:num) = (e:num) [48];
          assume (P:num->bool) (e:num) [49];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),46,49,48;
        (P:num->bool) (e:num)
        ==> (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num)) [50]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),46,47;
        (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num))
        ==> (P:num->bool) (e:num) [51]
        proof
          assume !(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num) [52];
          (e:num) = (e:num) [53]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),46,52;
          (P:num->bool) (e:num) [54]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),46,52,53;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),46,52,54;
        (P:num->bool) (e:num) =
        (!(d:num). (d:num) = (e:num) ==> (P:num->bool) (d:num)) [55]
          by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),46,50,51;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),46,55;
      (P:num->bool) (e:num) =
      (!(d:num).
           ((d:num) = (e:num) ==> (P:num->bool) (d:num)) /\
           ((e:num) = 0 /\ (d:num) = 0 ==> (P:num->bool) (d:num))) [56]
        by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "e = 0")),34,45;
      (P:num->bool) (e:num) =
      (!(d:num).
           ((d:num) = (e:num) ==> (P:num->bool) (d:num)) /\
           (((y:num) + (e:num)) + (d:num) = (y:num)
            ==> (P:num->bool) (d:num))) [57]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; EQ_ADD_LCANCEL_0; ADD_EQ_0]),56;
      (P:num->bool) (e:num) =
      (!(d:num).
           ((e:num) = (d:num) ==> (P:num->bool) (d:num)) /\
           ((y:num) = ((y:num) + (e:num)) + (d:num)
            ==> (P:num->bool) (d:num))) [58]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ]),57;
      (P:num->bool) ((e:num) + 0) =
      (!(d:num).
           ((y:num) + (e:num) = (y:num) + (d:num)
            ==> (P:num->bool) (d:num)) /\
           ((y:num) = ((y:num) + (e:num)) + (d:num)
            ==> (P:num->bool) (d:num))) [59]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; EQ_ADD_LCANCEL]),58;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [dist; ADD_SUB; ADD_SUB2; ADD_SUBR; ADD_SUBR2]),59;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "e:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),32,33;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPECL [parse_term "x:num"; parse_term "y:num"] LE_CASES)),2,31;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now some more theorems.                                                   *)
(* ------------------------------------------------------------------------- *)

let DIST_LE_CASES,DIST_ADDBOUND,DIST_TRIANGLE,DIST_ADD2,DIST_ADD2_REV =
  ((Miz3_inline.theorem "@binding:realax.ml:125:4:DIST_LE_CASES:0" {miz|!(m:num) (n:num) (p:num).
    ((dist:num#num->num) ((m:num),(n:num)) <= (p:num)) =
    ((m:num) <= (n:num) + (p:num) /\ (n:num) <= (m:num) + (p:num)) [1]
proof
  !(n:num) (m:num) (p:num).
      ((dist:num#num->num) ((m:num),(n:num)) <= (p:num)) =
      ((m:num) <= (n:num) + (p:num) /\ (n:num) <= (m:num) + (p:num)) [2]
  proof
    let n m p be num;
    !(d:num).
        ((d:num) <= (p:num)) =
        ((n:num) + (d:num) <= (n:num) + (p:num) /\
         (n:num) <= ((n:num) + (d:num)) + (p:num)) [3]
    proof
      let d be num;
    qed by REWRITE_TAC [GSYM ADD_ASSOC; LE_ADD; LE_ADD_LCANCEL];
    !(d:num).
    ((d:num) <= (p:num)) =
    ((m:num) <= ((m:num) + (d:num)) + (p:num) /\
     (m:num) + (d:num) <= (m:num) + (p:num)) [4]
    proof
      let d be num;
    qed by REWRITE_TAC [GSYM ADD_ASSOC; LE_ADD; LE_ADD_LCANCEL];
  qed
    by MIZ3_HOL_BRANCHES [] 2 (exec_tactic "let DIST_ELIM_TAC =\n  let conv =\n    HIGHER_REWRITE_CONV [SUB_ELIM_THM; COND_ELIM_THM; DIST_ELIM_THM] false in\n  then_ (then_ (then_ (CONV_TAC conv) (TRY GEN_TAC)) CONJ_TAC)\n    (DISCH_THEN\n       (fun th ->\n          then_ (SUBST_ALL_TAC th)\n            (let (l, r) = dest_eq (concl th) in\n             if (is_var l) && (not (vfree_in l r))\n             then ALL_TAC\n             else ASSUME_TAC th))) in\nREPEAT DIST_ELIM_TAC"),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}),(Miz3_inline.theorem "@binding:realax.ml:125:18:DIST_ADDBOUND:0" {miz|!(m:num) (n:num).
    (dist:num#num->num) ((m:num),(n:num)) <= (m:num) + (n:num) [1]
proof
  let m n be num;
  !(d:num). (d:num) <= ((n:num) + (d:num)) + (n:num) [2]
  proof
    let d be num;
    (d:num) <= (n:num) + (n:num) + (d:num) [3]
      by REWRITE_TAC [ADD_ASSOC; LE_ADDR];
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3;
  !(d:num). (d:num) <= (m:num) + (m:num) + (d:num) [4]
  proof
    let d be num;
    (d:num) <= (m:num) + (m:num) + (d:num) [5]
      by REWRITE_TAC [ADD_ASSOC; LE_ADDR];
  qed by MIZ3_HOL_BRANCHES [] 1 (ALL_TAC),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (exec_tactic "let DIST_ELIM_TAC =\n  let conv =\n    HIGHER_REWRITE_CONV [SUB_ELIM_THM; COND_ELIM_THM; DIST_ELIM_THM] false in\n  then_ (then_ (then_ (CONV_TAC conv) (TRY GEN_TAC)) CONJ_TAC)\n    (DISCH_THEN\n       (fun th ->\n          then_ (SUBST_ALL_TAC th)\n            (let (l, r) = dest_eq (concl th) in\n             if (is_var l) && (not (vfree_in l r))\n             then ALL_TAC\n             else ASSUME_TAC th))) in\nDIST_ELIM_TAC"),2,4;
|miz}),(Miz3_inline.theorem "@binding:realax.ml:125:32:DIST_TRIANGLE:0" {miz|!(m:num) (n:num) (p:num).
    (dist:num#num->num) ((m:num),(p:num)) <=
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) [1]
proof
  (!(m:num) (n:num) (p:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num),(n:num)) +
       (dist:num#num->num) ((n:num),(p:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) <=
       (dist:num#num->num) ((m:num),(p:num)) +
       (dist:num#num->num) ((n:num),(q:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) +
       (dist:num#num->num) ((n:num),(q:num))) [2]
    by exec_tactic "let DIST_ELIM_TAC =\n  let conv =\n    HIGHER_REWRITE_CONV [SUB_ELIM_THM; COND_ELIM_THM; DIST_ELIM_THM] false in\n  then_ (then_ (then_ (CONV_TAC conv) (TRY GEN_TAC)) CONJ_TAC)\n    (DISCH_THEN\n       (fun th ->\n          then_ (SUBST_ALL_TAC th)\n            (let (l, r) = dest_eq (concl th) in\n             if (is_var l) && (not (vfree_in l r))\n             then ALL_TAC\n             else ASSUME_TAC th))) in\nlet DIST_ELIM_TAC' =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_ (then_ (REPEAT STRIP_TAC) (REPEAT DIST_ELIM_TAC))\n                (REWRITE_TAC [GSYM NOT_LT; LT_EXISTS]))\n             (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC))) (POP_ASSUM MP_TAC))\n       (CONV_TAC (LAND_CONV NUM_CANCEL_CONV)))\n    (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]) in\nDIST_ELIM_TAC'";
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. dist(m,p) <= dist(m,n) + dist(n,p)) /\\\n     (!m n p q. dist(m + n,p + q) <= dist(m,p) + dist(n,q)) /\\\n     (!m n p q. dist(m,p) <= dist(m + n,p + q) + dist(n,q))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),2;
|miz}),(Miz3_inline.theorem "@binding:realax.ml:125:46:DIST_ADD2:0" {miz|!(m:num) (n:num) (p:num) (q:num).
    (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) <=
    (dist:num#num->num) ((m:num),(p:num)) +
    (dist:num#num->num) ((n:num),(q:num)) [1]
proof
  (!(m:num) (n:num) (p:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num),(n:num)) +
       (dist:num#num->num) ((n:num),(p:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) <=
       (dist:num#num->num) ((m:num),(p:num)) +
       (dist:num#num->num) ((n:num),(q:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) +
       (dist:num#num->num) ((n:num),(q:num))) [2]
    by exec_tactic "let DIST_ELIM_TAC =\n  let conv =\n    HIGHER_REWRITE_CONV [SUB_ELIM_THM; COND_ELIM_THM; DIST_ELIM_THM] false in\n  then_ (then_ (then_ (CONV_TAC conv) (TRY GEN_TAC)) CONJ_TAC)\n    (DISCH_THEN\n       (fun th ->\n          then_ (SUBST_ALL_TAC th)\n            (let (l, r) = dest_eq (concl th) in\n             if (is_var l) && (not (vfree_in l r))\n             then ALL_TAC\n             else ASSUME_TAC th))) in\nlet DIST_ELIM_TAC' =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_ (then_ (REPEAT STRIP_TAC) (REPEAT DIST_ELIM_TAC))\n                (REWRITE_TAC [GSYM NOT_LT; LT_EXISTS]))\n             (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC))) (POP_ASSUM MP_TAC))\n       (CONV_TAC (LAND_CONV NUM_CANCEL_CONV)))\n    (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]) in\nDIST_ELIM_TAC'";
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. dist(m,p) <= dist(m,n) + dist(n,p)) /\\\n     (!m n p q. dist(m + n,p + q) <= dist(m,p) + dist(n,q)) /\\\n     (!m n p q. dist(m,p) <= dist(m + n,p + q) + dist(n,q))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),2;
|miz}),(Miz3_inline.theorem "@binding:realax.ml:125:56:DIST_ADD2_REV:0" {miz|!(m:num) (n:num) (p:num) (q:num).
    (dist:num#num->num) ((m:num),(p:num)) <=
    (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) +
    (dist:num#num->num) ((n:num),(q:num)) [1]
proof
  (!(m:num) (n:num) (p:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num),(n:num)) +
       (dist:num#num->num) ((n:num),(p:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) <=
       (dist:num#num->num) ((m:num),(p:num)) +
       (dist:num#num->num) ((n:num),(q:num))) /\
  (!(m:num) (n:num) (p:num) (q:num).
       (dist:num#num->num) ((m:num),(p:num)) <=
       (dist:num#num->num) ((m:num) + (n:num),(p:num) + (q:num)) +
       (dist:num#num->num) ((n:num),(q:num))) [2]
    by exec_tactic "let DIST_ELIM_TAC =\n  let conv =\n    HIGHER_REWRITE_CONV [SUB_ELIM_THM; COND_ELIM_THM; DIST_ELIM_THM] false in\n  then_ (then_ (then_ (CONV_TAC conv) (TRY GEN_TAC)) CONJ_TAC)\n    (DISCH_THEN\n       (fun th ->\n          then_ (SUBST_ALL_TAC th)\n            (let (l, r) = dest_eq (concl th) in\n             if (is_var l) && (not (vfree_in l r))\n             then ALL_TAC\n             else ASSUME_TAC th))) in\nlet DIST_ELIM_TAC' =\n  then_\n    (then_\n       (then_\n          (then_\n             (then_ (then_ (REPEAT STRIP_TAC) (REPEAT DIST_ELIM_TAC))\n                (REWRITE_TAC [GSYM NOT_LT; LT_EXISTS]))\n             (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC))) (POP_ASSUM MP_TAC))\n       (CONV_TAC (LAND_CONV NUM_CANCEL_CONV)))\n    (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]) in\nDIST_ELIM_TAC'";
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. dist(m,p) <= dist(m,n) + dist(n,p)) /\\\n     (!m n p q. dist(m + n,p + q) <= dist(m,p) + dist(n,q)) /\\\n     (!m n p q. dist(m,p) <= dist(m + n,p + q) + dist(n,q))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),2;
|miz}));;

let DIST_TRIANGLE_LE = Miz3_inline.prove
 (`!m n p q. dist(m,n) + dist(n,p) <= q ==> dist(m,p) <= q`,
  ("@binding:realax.ml:156:4:DIST_TRIANGLE_LE:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) <=
    (q:num)
    ==> (dist:num#num->num) ((m:num),(p:num)) <= (q:num) [1]
proof
  !(n:num) (m:num) (p:num) (q:num).
      (dist:num#num->num) ((m:num),(n:num)) +
      (dist:num#num->num) ((n:num),(p:num)) <=
      (q:num)
      ==> (dist:num#num->num) ((m:num),(p:num)) <= (q:num) [2]
  proof
    let n m p q be num;
    assume (dist:num#num->num) ((m:num),(n:num)) +
           (dist:num#num->num) ((n:num),(p:num)) <=
           (q:num) [3];
    (dist:num#num->num) ((m:num),(p:num)) <=
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) /\
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) <=
    (q:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIST_TRIANGLE]),3;
    ?(n:num).
        (dist:num#num->num) ((m:num),(p:num)) <= (n:num) /\
        (n:num) <= (q:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "dist(m,n) + dist(n,p)")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LE_TRANS),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIST_TRIANGLES_LE = Miz3_inline.prove
 (`!m n p q r s.
        dist(m,n) <= r /\ dist(p,q) <= s ==> dist(m,p) <= dist(n,q) + r + s`,
  ("@binding:realax.ml:161:4:DIST_TRIANGLES_LE:0", {miz|!(m:num) (n:num) (p:num) (q:num) (r:num) (s:num).
    (dist:num#num->num) ((m:num),(n:num)) <= (r:num) /\
    (dist:num#num->num) ((p:num),(q:num)) <= (s:num)
    ==> (dist:num#num->num) ((m:num),(p:num)) <=
        (dist:num#num->num) ((n:num),(q:num)) + (r:num) + (s:num) [1]
proof
  !(m:num) (p:num) (n:num) (q:num) (r:num) (s:num).
      (dist:num#num->num) ((p:num),(q:num)) <= (s:num)
      ==> (dist:num#num->num) ((m:num),(n:num)) <= (r:num)
      ==> (dist:num#num->num) ((m:num),(p:num)) <=
          (dist:num#num->num) ((n:num),(q:num)) + (r:num) + (s:num) [2]
  proof
    let m p n q r s be num;
    assume (dist:num#num->num) ((p:num),(q:num)) <= (s:num) [3];
    assume (dist:num#num->num) ((m:num),(n:num)) <= (r:num) [4];
    (dist:num#num->num) ((q:num),(p:num)) <= (s:num) [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),4,3,3;
    (dist:num#num->num) ((n:num),(q:num)) +
    (dist:num#num->num) ((q:num),(p:num)) <=
    (dist:num#num->num) ((n:num),(q:num)) + (s:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_ADD_LCANCEL]),4,3,5;
    (dist:num#num->num) ((n:num),(q:num)) +
    (dist:num#num->num) ((q:num),(p:num)) <=
    (s:num) + (dist:num#num->num) ((n:num),(q:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),4,3,6;
    ?(n':num).
        (dist:num#num->num) ((n:num),(n':num)) +
        (dist:num#num->num) ((n':num),(p:num)) <=
        (s:num) + (dist:num#num->num) ((n:num),(q:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q:num")),4,3,7;
    (dist:num#num->num) ((n:num),(p:num)) <=
    (s:num) + (dist:num#num->num) ((n:num),(q:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIST_TRIANGLE_LE),4,3,8;
    (dist:num#num->num) ((m:num),(n:num)) <= (r:num) /\
    (dist:num#num->num) ((n:num),(p:num)) <=
    (s:num) + (dist:num#num->num) ((n:num),(q:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,9;
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) <=
    (r:num) + (s:num) + (dist:num#num->num) ((n:num),(q:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),4,3,10;
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) <=
    ((r:num) + (s:num)) + (dist:num#num->num) ((n:num),(q:num)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),4,3,11;
    (dist:num#num->num) ((m:num),(n:num)) +
    (dist:num#num->num) ((n:num),(p:num)) <=
    (dist:num#num->num) ((n:num),(q:num)) + (r:num) + (s:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),4,3,12;
    ?(n':num).
        (dist:num#num->num) ((m:num),(n':num)) +
        (dist:num#num->num) ((n':num),(p:num)) <=
        (dist:num#num->num) ((n:num),(q:num)) + (r:num) + (s:num) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIST_TRIANGLE_LE),4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful lemmas about bounds.                                               *)
(* ------------------------------------------------------------------------- *)

let BOUNDS_LINEAR = Miz3_inline.prove
 (`!A B C. (!n. A * n <= B * n + C) <=> A <= B`,
  ("@binding:realax.ml:176:4:BOUNDS_LINEAR:0", {miz|!(A:num) (B:num) (C:num).
    (!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num)) =
    ((A:num) <= (B:num)) [1]
proof
  !(C:num) (A:num) (B:num).
      (!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num)) =
      ((A:num) <= (B:num)) [2]
  proof
    let C A B be num;
    !(d:num).
        ~(!(n:num).
              ((B:num) + (SUC:num->num) (d:num)) * (n:num) <=
              (B:num) * (n:num) + (C:num)) [3]
    proof
      let d be num;
      (C:num) <= ((d:num) + (d:num) * (C:num)) + (C:num) [4]
        by REWRITE_TAC [ADD_ASSOC; LE_ADDR];
      (SUC:num->num) (d:num) * (SUC:num->num) (C:num) <= (C:num)
      ==> (F:bool) [5]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_LE; MULT_CLAUSES; ADD_CLAUSES; LT_SUC_LE]),4;
      ~(!(n:num). (SUC:num->num) (d:num) * (n:num) <= (C:num)) [6]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "SUC C")))),5;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL]),6;
    (B:num) < (A:num)
    ==> ~(!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LT_EXISTS]))),3;
    ~((A:num) <= (B:num))
    ==> ~(!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_LE]),7;
    (!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num))
    ==> (A:num) <= (B:num) [9]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),8;
    !(d:num) (n:num).
        (A:num) * (n:num) <= ((A:num) + (d:num)) * (n:num) + (C:num) [10]
    proof
      let d be num;
    qed by REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD];
    (A:num) <= (B:num)
    ==> (!(n:num). (A:num) * (n:num) <= (B:num) * (n:num) + (C:num)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS]))),10;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BOUNDS_LINEAR_0 = Miz3_inline.prove
 (`!A B. (!n. A * n <= B) <=> (A = 0)`,
  ("@binding:realax.ml:188:4:BOUNDS_LINEAR_0:0", {miz|!(A:num) (B:num).
    (!(n:num). (A:num) * (n:num) <= (B:num)) = (A:num) = 0 [1]
proof
  !(B:num) (A:num).
      (!(n:num). (A:num) * (n:num) <= (B:num)) = (A:num) = 0 [2]
  proof
    let B A be num;
    (!(n:num). (A:num) * (n:num) <= 0 * (n:num) + (B:num)) = ((A:num) <= 0)
    ==> (!(n:num). (A:num) * (n:num) <= (B:num)) = (A:num) = 0 [3]
      by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE];
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL [parse_term "A:num"; parse_term "0"; parse_term "B:num"]
     BOUNDS_LINEAR)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let BOUNDS_DIVIDED = Miz3_inline.prove
 (`!P. (?B. !n. P(n) <= B) <=>
       (?A B. !n. n * P(n) <= A * n + B)`,
  ("@binding:realax.ml:193:4:BOUNDS_DIVIDED:0", {miz|!(P:num->num).
    (?(B:num). !(n:num). (P:num->num) (n:num) <= (B:num)) =
    (?(A:num) (B:num).
         !(n:num).
             (n:num) * (P:num->num) (n:num) <=
             (A:num) * (n:num) + (B:num)) [1]
proof
  let P be num->num;
  !(B:num).
      (!(n:num). (P:num->num) (n:num) <= (B:num))
      ==> (?(A:num) (B':num).
               !(n:num).
                   (n:num) * (P:num->num) (n:num) <=
                   (A:num) * (n:num) + (B':num)) [2]
  proof
    let B be num;
    assume !(n:num). (P:num->num) (n:num) <= (B:num) [3];
    !(n:num). (n:num) * (P:num->num) (n:num) <= (B:num) * (n:num) + 0 [4]
    proof
      let n be num;
      (n:num) * (P:num->num) (n:num) <= (n:num) * (B:num) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3;
      (n:num) * (P:num->num) (n:num) <= (B:num) * (n:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "B:num"; parse_term "0"]),3,4;
  (?(B:num). !(n:num). (P:num->num) (n:num) <= (B:num))
  ==> (?(A:num) (B:num).
           !(n:num).
               (n:num) * (P:num->num) (n:num) <=
               (A:num) * (n:num) + (B:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  !(A:num) (B:num).
      (!(n:num).
           (n:num) * (P:num->num) (n:num) <=
           (A:num) * (n:num) + (B:num))
      ==> (?(B':num). !(n:num). (P:num->num) (n:num) <= (B':num)) [8]
  proof
    let A B be num;
    assume !(n:num).
               (n:num) * (P:num->num) (n:num) <=
               (A:num) * (n:num) + (B:num) [9];
    !(n:num).
        (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num) [10]
    proof
      let n be num;
      (n:num) = 0
      ==> ((n:num) * (P:num->num) (n:num) <=
           (n:num) * ((P:num->num) 0 + (A:num) + (B:num))) =
          ((n:num) = 0 \/
           (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num))
      ==> (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num) [11]
      proof
        assume (n:num) = 0 [12];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_ADD]),9,12;
      ~((n:num) = 0)
      ==> ((n:num) * (P:num->num) (n:num) <=
           (n:num) * ((P:num->num) 0 + (A:num) + (B:num))) =
          ((n:num) = 0 \/
           (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num))
      ==> (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num) [13]
      proof
        assume ~((n:num) = 0) [14];
        ~(0 = 0) ==> (B:num) <= (B:num) * 0 [15]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; LE_ADD]),9;
        !(n:num).
            (~((n:num) = 0) ==> (B:num) <= (B:num) * (n:num))
            ==> ~((SUC:num->num) (n:num) = 0)
            ==> (B:num) <= (B:num) * (SUC:num->num) (n:num) [16]
        proof
          let n be num;
          assume ~((n:num) = 0) ==> (B:num) <= (B:num) * (n:num) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LE_ADD]),9,17;
        !(n:num). ~((n:num) = 0) ==> (B:num) <= (B:num) * (n:num) [18]
          by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),9,15,16;
        ~((n:num) = 0) ==> (B:num) <= (B:num) * (n:num) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),9,18;
        (B:num) <= (B:num) * (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),9,14,19;
        (B:num) <= (B:num) * (n:num) /\
        (B:num) * (n:num) <=
        (B:num) * (n:num) + (P:num->num) 0 * (n:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_ADD]),9,14,20;
        ?(n':num).
            (B:num) <= (n':num) /\
            (n':num) <= (B:num) * (n:num) + (P:num->num) 0 * (n:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B * n")),9,14,21;
        (B:num) <= (B:num) * (n:num) + (P:num->num) 0 * (n:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),9,14,22;
        (A:num) * (n:num) + (B:num) <=
        ((A:num) * (n:num) + (B:num) * (n:num)) +
        (P:num->num) 0 * (n:num) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC; LE_ADD_LCANCEL]),9,14,23;
        (A:num) * (n:num) + (B:num) <=
        ((n:num) * (A:num) + (n:num) * (B:num)) +
        (n:num) * (P:num->num) 0 [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),9,14,24;
        (A:num) * (n:num) + (B:num) <=
        (n:num) * (P:num->num) 0 +
        (n:num) * (A:num) +
        (n:num) * (B:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),9,14,25;
        (A:num) * (n:num) + (B:num) <=
        (n:num) * ((P:num->num) 0 + (A:num) + (B:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB]),9,14,26;
        (n:num) * (P:num->num) (n:num) <= (A:num) * (n:num) + (B:num) /\
        (A:num) * (n:num) + (B:num) <=
        (n:num) * ((P:num->num) 0 + (A:num) + (B:num)) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,14,27;
        ?(n':num).
            (n:num) * (P:num->num) (n:num) <= (n':num) /\
            (n':num) <= (n:num) * ((P:num->num) 0 + (A:num) + (B:num)) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "A * n + B")),9,14,28;
        (n:num) * (P:num->num) (n:num) <=
        (n:num) * ((P:num->num) 0 + (A:num) + (B:num)) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),9,14,29;
        ((n:num) * (P:num->num) (n:num) <=
         (n:num) * ((P:num->num) 0 + (A:num) + (B:num))) =
        ((P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num))
        ==> (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),9,14,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_ADD]),9,14,31;
      ((n:num) * (P:num->num) (n:num) <=
       (n:num) * ((P:num->num) 0 + (A:num) + (B:num))) =
      ((n:num) = 0 \/
       (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num))
      ==> (P:num->num) (n:num) <= (P:num->num) 0 + (A:num) + (B:num) [32]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),9,11,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL
     [parse_term "n:num";
     parse_term "(P:num->num) n";
     parse_term "P(0) + A + B"] LE_MULT_LCANCEL)),9,32;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "P(0) + A + B")),9,10;
  (?(A:num) (B:num).
       !(n:num).
           (n:num) * (P:num->num) (n:num) <=
           (A:num) * (n:num) + (B:num))
  ==> (?(B:num). !(n:num). (P:num->num) (n:num) <= (B:num)) [33]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),8;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,33;
|miz}));;

let BOUNDS_NOTZERO = Miz3_inline.prove
 (`!P A B. (P 0 0 = 0) /\ (!m n. P m n <= A * (m + n) + B) ==>
       (?B. !m n. P m n <= B * (m + n))`,
  ("@binding:realax.ml:216:4:BOUNDS_NOTZERO:0", {miz|!(P:num->num->num) (A:num) (B:num).
    (P:num->num->num) 0 0 = 0 /\
    (!(m:num) (n:num).
         (P:num->num->num) (m:num) (n:num) <=
         (A:num) * ((m:num) + (n:num)) + (B:num))
    ==> (?(B':num).
             !(m:num) (n:num).
                 (P:num->num->num) (m:num) (n:num) <=
                 (B':num) * ((m:num) + (n:num))) [1]
proof
  !(A:num) (B:num) (P:num->num->num).
      (!(m:num) (n:num).
           (P:num->num->num) (m:num) (n:num) <=
           (A:num) * ((m:num) + (n:num)) + (B:num))
      ==> (P:num->num->num) 0 0 = 0
      ==> (?(B':num).
               !(m:num) (n:num).
                   (P:num->num->num) (m:num) (n:num) <=
                   (B':num) * ((m:num) + (n:num))) [2]
  proof
    let A B be num;
    let P be num->num->num;
    assume !(m:num) (n:num).
               (P:num->num->num) (m:num) (n:num) <=
               (A:num) * ((m:num) + (n:num)) + (B:num) [3];
    assume (P:num->num->num) 0 0 = 0 [4];
    !(m:num) (n:num).
        (P:num->num->num) (m:num) (n:num) <=
        ((A:num) + (B:num)) * ((m:num) + (n:num)) [5]
    proof
      let m n be num;
      (m:num) + (n:num) = 0
      ==> (P:num->num->num) (m:num) (n:num) <=
          ((A:num) + (B:num)) * ((m:num) + (n:num)) [6]
      proof
        assume (m:num) + (n:num) = 0 [7];
        (m:num) = 0 /\ (n:num) = 0
        ==> (P:num->num->num) (m:num) (n:num) <=
            ((A:num) + (B:num)) * ((m:num) + (n:num)) [8]
        proof
          assume (m:num) = 0 /\ (n:num) = 0 [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_0]),4,3,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ADD_EQ_0])),4,3,7,8;
      ~((m:num) + (n:num) = 0)
      ==> (P:num->num->num) (m:num) (n:num) <=
          ((A:num) + (B:num)) * ((m:num) + (n:num)) [10]
      proof
        assume ~((m:num) + (n:num) = 0) [11];
        ~(0 = 0) ==> (B:num) <= (B:num) * 0 [12]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_CLAUSES; LE_ADD]),4,3;
        !(p:num).
            (~((p:num) = 0) ==> (B:num) <= (B:num) * (p:num))
            ==> ~((SUC:num->num) (p:num) = 0)
            ==> (B:num) <= (B:num) * (SUC:num->num) (p:num) [13]
        proof
          let p be num;
          assume ~((p:num) = 0) ==> (B:num) <= (B:num) * (p:num) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_CLAUSES; LE_ADD]),4,3,14;
        !(p:num). ~((p:num) = 0) ==> (B:num) <= (B:num) * (p:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,12,13;
        ~((m:num) + (n:num) = 0)
        ==> (B:num) <= (B:num) * ((m:num) + (n:num)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "m + n"), (parse_term "p:num"))),4,3,15;
        (B:num) <= (B:num) * ((m:num) + (n:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m + n = 0)")),4,3,11,16;
        (A:num) * ((m:num) + (n:num)) + (B:num) <=
        ((A:num) + (B:num)) * ((m:num) + (n:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL]),4,3,11,17;
        (P:num->num->num) (m:num) (n:num) <=
        (A:num) * ((m:num) + (n:num)) + (B:num) /\
        (A:num) * ((m:num) + (n:num)) + (B:num) <=
        ((A:num) + (B:num)) * ((m:num) + (n:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,11,18;
        ?(n':num).
            (P:num->num->num) (m:num) (n:num) <= (n':num) /\
            (n':num) <= ((A:num) + (B:num)) * ((m:num) + (n:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "A * (m + n) + B")),4,3,11,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,11,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m + n = 0")),4,3,6,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "A + B")),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let BOUNDS_IGNORE = Miz3_inline.prove
 (`!P Q. (?B. !i. P(i) <= Q(i) + B) <=>
         (?B N. !i. N <= i ==> P(i) <= Q(i) + B)`,
  ("@binding:realax.ml:227:4:BOUNDS_IGNORE:0", {miz|!(P:num->num) (Q:num->num).
    (?(B:num).
         !(i:num).
             (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num)) =
    (?(B:num) (N:num).
         !(i:num).
             (N:num) <= (i:num)
             ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num)) [1]
proof
  let P Q be num->num;
  !(B:num).
      (!(i:num).
           (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
      ==> (?(B':num) (N:num).
               !(i:num).
                   (N:num) <= (i:num)
                   ==> (P:num->num) (i:num) <=
                       (Q:num->num) (i:num) + (B':num)) [2]
  proof
    let B be num;
    assume !(i:num).
               (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num) [3];
    ?(N:num).
        !(i:num).
            (N:num) <= (i:num)
            ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),3,4;
  (?(B:num).
       !(i:num). (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
  ==> (?(B:num) (N:num).
           !(i:num).
               (N:num) <= (i:num)
               ==> (P:num->num) (i:num) <=
                   (Q:num->num) (i:num) + (B:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  !(N:num) (B:num).
      (!(i:num).
           (N:num) <= (i:num)
           ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
      ==> (?(B':num).
               !(i:num).
                   (P:num->num) (i:num) <=
                   (Q:num->num) (i:num) + (B':num)) [6]
  proof
    let N B be num;
    assume !(i:num).
               (N:num) <= (i:num)
               ==> (P:num->num) (i:num) <=
                   (Q:num->num) (i:num) + (B:num) [7];
    !(B:num).
        (!(i:num).
             (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
        ==> (?(B':num).
                 !(i:num).
                     (P:num->num) (i:num) <=
                     (Q:num->num) (i:num) + (B':num)) [8]
    proof
      let B be num;
      assume !(i:num).
                 (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num) [9];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),9,9;
    !(B:num).
        (!(i:num).
             0 <= (i:num)
             ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
        ==> (?(B':num).
                 !(i:num).
                     (P:num->num) (i:num) <=
                     (Q:num->num) (i:num) + (B':num)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_0]),8;
    !(N:num).
        (!(B:num).
             (!(i:num).
                  (N:num) <= (i:num)
                  ==> (P:num->num) (i:num) <=
                      (Q:num->num) (i:num) + (B:num))
             ==> (?(B':num).
                      !(i:num).
                          (P:num->num) (i:num) <=
                          (Q:num->num) (i:num) + (B':num)))
        ==> (!(B:num).
                 (!(i:num).
                      (SUC:num->num) (N:num) <= (i:num)
                      ==> (P:num->num) (i:num) <=
                          (Q:num->num) (i:num) + (B:num))
                 ==> (?(B':num).
                          !(i:num).
                              (P:num->num) (i:num) <=
                              (Q:num->num) (i:num) + (B':num))) [12]
    proof
      let N be num;
      assume !(B:num).
                 (!(i:num).
                      (N:num) <= (i:num)
                      ==> (P:num->num) (i:num) <=
                          (Q:num->num) (i:num) + (B:num))
                 ==> (?(B':num).
                          !(i:num).
                              (P:num->num) (i:num) <=
                              (Q:num->num) (i:num) + (B':num)) [13];
      let B be num;
      assume !(i:num).
                 (SUC:num->num) (N:num) <= (i:num)
                 ==> (P:num->num) (i:num) <=
                     (Q:num->num) (i:num) + (B:num) [14];
      !(i:num).
          (N:num) <= (i:num)
          ==> (P:num->num) (i:num) <=
              (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [15]
      proof
        let i be num;
        assume (N:num) <= (i:num) [16];
        (SUC:num->num) (N:num) <= (i:num)
        ==> (P:num->num) (i:num) <=
            (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [17]
        proof
          assume (SUC:num->num) (N:num) <= (i:num) [18];
          (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),13,14,16,18,18;
          (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num) /\
          (Q:num->num) (i:num) + (B:num) <=
          (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD; ADD_ASSOC]),13,14,16,18,19;
          ?(n:num).
              (P:num->num) (i:num) <= (n:num) /\
              (n:num) <=
              (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Q(i:num) + B")),13,14,16,18,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),13,14,16,18,21;
        ~((SUC:num->num) (N:num) <= (i:num))
        ==> (P:num->num) (i:num) <=
            (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [22]
        proof
          assume ~((SUC:num->num) (N:num) <= (i:num)) [23];
          (P:num->num) (N:num) <=
          (P:num->num) (N:num) + (Q:num->num) (N:num) + (B:num) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LE_ADD]),13,14,16;
          (P:num->num) (N:num) <=
          ((Q:num->num) (N:num) + (B:num)) + (P:num->num) (N:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),13,14,16,24;
          (P:num->num) (N:num) <=
          (Q:num->num) (N:num) + (B:num) + (P:num->num) (N:num) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_ASSOC]),13,14,16,25;
          (i:num) = (N:num)
          ==> (P:num->num) (i:num) <=
              (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),13,14,16,26;
          (i:num) = (N:num) \/ (i:num) < (N:num)
          ==> (P:num->num) (i:num) <=
              (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LE]),13,14,16,27;
          ~((SUC:num->num) (N:num) <= (i:num))
          ==> (P:num->num) (i:num) <=
              (Q:num->num) (i:num) + (B:num) + (P:num->num) (N:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_LE; LT]),13,14,16,28;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SUC N <= i)")),13,14,16,23,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "SUC N <= i")),13,14,16,17,22;
      ?(B:num).
          !(i:num).
              (N:num) <= (i:num)
              ==> (P:num->num) (i:num) <=
                  (Q:num->num) (i:num) + (B:num) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B + P(N:num)")),13,14,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),13,14,31;
    !(N:num) (B:num).
        (!(i:num).
             (N:num) <= (i:num)
             ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
        ==> (?(B':num).
                 !(i:num).
                     (P:num->num) (i:num) <=
                     (Q:num->num) (i:num) + (B':num)) [34]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),11,12;
    !(B:num).
        (!(i:num).
             (N:num) <= (i:num)
             ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
        ==> (?(B':num).
                 !(i:num).
                     (P:num->num) (i:num) <=
                     (Q:num->num) (i:num) + (B':num)) [35]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "N:num"), (parse_term "N:num"))),34;
    (!(i:num).
         (N:num) <= (i:num)
         ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
    ==> (?(B':num).
             !(i:num).
                 (P:num->num) (i:num) <=
                 (Q:num->num) (i:num) + (B':num)) [36]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "B:num"), (parse_term "B:num"))),35;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,36;
  (?(B:num) (N:num).
       !(i:num).
           (N:num) <= (i:num)
           ==> (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num))
  ==> (?(B:num).
           !(i:num).
               (P:num->num) (i:num) <= (Q:num->num) (i:num) + (B:num)) [37]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,37;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define type of nearly-multiplicative functions. This is equivalent to     *)
(* being nearly-additive, hence the name, but it is easier to work with this *)
(* formulation rather than actually derive it from nearly-additivity.        *)
(* ------------------------------------------------------------------------- *)

let is_nadd = new_definition
  `is_nadd x <=> (?B. !m n. dist(m * x(n),n * x(m)) <= B * (m + n))`;;

let is_nadd_0 = Miz3_inline.prove
 (`is_nadd (\n. 0)`,
  ("@binding:realax.ml:256:4:is_nadd_0:0", {miz|(is_nadd:(num->num)->bool) (\(n:num). 0) [1] by REWRITE_TAC [is_nadd; MULT_CLAUSES; DIST_REFL; LE_0];
|miz}));;

let nadd_abs,nadd_rep =
  new_basic_type_definition "nadd" ("mk_nadd","dest_nadd") is_nadd_0;;

override_interface ("fn",`dest_nadd`);;
override_interface ("afn",`mk_nadd`);;

(* ------------------------------------------------------------------------- *)
(* Properties of nearly-multiplicative / nearly-additive functions.          *)
(* ------------------------------------------------------------------------- *)

let NADD_CAUCHY = Miz3_inline.prove
 (`!x. ?B. !m n. dist(m * fn x n,n * fn x m) <= B * (m + n)`,
  ("@binding:realax.ml:270:4:NADD_CAUCHY:0", {miz|!(x:nadd).
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [1] by REWRITE_TAC [GSYM is_nadd; nadd_rep; nadd_abs; ETA_AX];
|miz}));;

let NADD_BOUND = Miz3_inline.prove
 (`!x. ?A B. !n. fn x n <= A * n + B`,
  ("@binding:realax.ml:274:4:NADD_BOUND:0", {miz|!(x:nadd).
    ?(A:num) (B:num).
        !(n:num).
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (A:num) * (n:num) + (B:num) [1]
proof
  let x be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B:num) * ((m:num) + (n:num)))
      ==> (?(A:num) (B':num).
               !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (A:num) * (n:num) + (B':num)) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)) [3];
    !(n:num).
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
        ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1) * (n:num) +
        (B:num) [4]
    proof
      let n be num;
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 1 +
      (B:num) * (n:num) +
      (B:num)
      ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B:num) * (n:num) +
           (dest_nadd:nadd->num->num) (x:nadd) 1 * (n:num)) +
          (B:num) [5] by REWRITE_TAC [ADD_AC; MULT_AC];
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 1 +
      (B:num) * ((n:num) + 1)
      ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1) * (n:num) +
          (B:num) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES]),5;
      (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 1 <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
      (B:num) * ((n:num) + 1) /\
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 1 +
      (B:num) * ((n:num) + 1)
      ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1) * (n:num) +
          (B:num) [7]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6;
      (dist:num#num->num)
      ((n:num) * (dest_nadd:nadd->num->num) (x:nadd) 1,
       1 * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      (B:num) * ((n:num) + 1)
      ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1) * (n:num) +
          (B:num) [8]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIST_LE_CASES; MULT_CLAUSES]),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "1"]))),3,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1";
  parse_term "B:num"]),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),2;
|miz}));;

let NADD_MULTIPLICATIVE = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x (m * n),m * fn x n) <= B * m + B`,
  ("@binding:realax.ml:284:4:NADD_MULTIPLICATIVE:0", {miz|!(x:nadd).
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
             (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (B:num) * (m:num) + (B:num) [1]
proof
  let x be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B:num) * ((m:num) + (n:num)))
      ==> (?(B':num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) * (n:num)),
                    (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B':num) * (m:num) + (B':num)) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)) [3];
    !(n:num) (m:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
         (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
        (B:num) +
        (dest_nadd:nadd->num->num) (x:nadd) 0 [4]
    proof
      let n m be num;
      (n:num) = 0
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
           (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
          (B:num) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 [5]
      proof
        assume (n:num) = 0 [6];
        ?(d:num). (B:num) * (m:num) + (B:num) = (d:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [GSYM EXISTS_REFL]),3,6;
        ?(d:num).
            ((B:num) * (m:num) +
             (m:num) * (dest_nadd:nadd->num->num) (x:nadd) 0) +
            (B:num) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 =
            ((dest_nadd:nadd->num->num) (x:nadd) 0 +
             (m:num) * (dest_nadd:nadd->num->num) (x:nadd) 0) +
            (d:num) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUM_CANCEL_CONV)),3,6,7;
        (dest_nadd:nadd->num->num) (x:nadd) 0 +
        (m:num) * (dest_nadd:nadd->num->num) (x:nadd) 0 <=
        ((B:num) * (m:num) +
         (m:num) * (dest_nadd:nadd->num->num) (x:nadd) 0) +
        (B:num) +
        (dest_nadd:nadd->num->num) (x:nadd) 0 [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXISTS]),3,6,8;
        (dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)) +
        (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
        ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
        (B:num) +
        (dest_nadd:nadd->num->num) (x:nadd) 0 [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; RIGHT_ADD_DISTRIB; MULT_AC]),3,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADDBOUND)),3,6,10;
      ~((n:num) = 0)
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
           (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
          (B:num) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 [11]
      proof
        assume ~((n:num) = 0) [12];
        ?(d:num).
            (m:num) * (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 0 +
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 0 =
            (d:num) [13] by REWRITE_TAC [GSYM EXISTS_REFL];
        ?(d:num).
            ((B:num) * (m:num) * (n:num) +
             (m:num) * (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 0) +
            (B:num) * (n:num) +
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) 0 =
            ((B:num) * (n:num) + (B:num) * (m:num) * (n:num)) + (d:num) [14]
          by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV NUM_CANCEL_CONV)),13;
        (B:num) * ((n:num) + (m:num) * (n:num)) <=
        (n:num) *
        (((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
         (B:num) +
         (dest_nadd:nadd->num->num) (x:nadd) 0) [15]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS; RIGHT_ADD_DISTRIB; LEFT_ADD_DISTRIB; MULT_AC]),14;
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
         ((m:num) * (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (n:num) *
        (((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
         (B:num) +
         (dest_nadd:nadd->num->num) (x:nadd) 0) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MATCH_MP_TAC LE_IMP)),3,15;
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
         ((n:num) * (m:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (n:num) *
        (((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
         (B:num) +
         (dest_nadd:nadd->num->num) (x:nadd) 0) [17] by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) LAND_CONV)
  [MULT_SYM]),3,16;
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
         (n:num) *
         (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (n:num) *
        (((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
         (B:num) +
         (dest_nadd:nadd->num->num) (x:nadd) 0) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_ASSOC]),3,17;
        ~((n:num) = 0)
        ==> (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
             (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
            (B:num) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 [19] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT (parse_term "(~a ==> b) <=> a \\/ b");
  GSYM LE_MULT_LCANCEL;
  DIST_LMUL]),3,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),3,12,19;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5,11;
    !(m:num) (n:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
         (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0) * (m:num) +
        (B:num) +
        (dest_nadd:nadd->num->num) (x:nadd) 0 [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0")),3,20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),2;
|miz}));;

let NADD_ADDITIVE = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x (m + n),fn x m + fn x n) <= B`,
  ("@binding:realax.ml:302:4:NADD_ADDITIVE:0", {miz|!(x:nadd).
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (B:num) [1]
proof
  let x be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B:num) * ((m:num) + (n:num)))
      ==> (?(B':num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) + (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B':num)) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)) [3];
    !(m:num) (n:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [4]
    proof
      let m n be num;
      (m:num) + (n:num) = 0
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [5]
      proof
        assume (m:num) + (n:num) = 0 [6];
        (m:num) = 0 /\ (n:num) = 0
        ==> (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [7]
        proof
          assume (m:num) = 0 /\ (n:num) = 0 [8];
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))) <=
          3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; DIST_LADD_0; LE_ADDR]),3,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),3,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ADD_EQ_0])),3,6,7;
      ~((m:num) + (n:num) = 0)
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [10]
      proof
        assume ~((m:num) + (n:num) = 0) [11];
        (B:num) * (m:num) = (B:num) * (m:num) [12]
          by MIZ3_HOL_CONTEXT [""] (REFL_TAC),3;
        ((B:num) * (m:num) + (B:num) * (m:num) + (B:num) * (m:num)) +
        (B:num) * (n:num) +
        (B:num) * (n:num) +
        (B:num) * (n:num) =
        ((B:num) * (m:num) + (B:num) * (m:num) + (B:num) * (n:num)) +
        (B:num) * (n:num) +
        (B:num) * (m:num) +
        (B:num) * (n:num) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_CANCEL_CONV),3,12;
        ((m:num) * (B:num) + (m:num) * (B:num) + (m:num) * (B:num)) +
        (n:num) * (B:num) +
        (n:num) * (B:num) +
        (n:num) * (B:num) =
        ((B:num) * (m:num) + (B:num) * (m:num) + (B:num) * (n:num)) +
        (B:num) * (n:num) +
        (B:num) * (m:num) +
        (B:num) * (n:num) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_AC]),3,13;
        ((m:num) + (n:num)) * (1 + 1 + 1) * (B:num) =
        (B:num) * ((m:num) + (m:num) + (n:num)) +
        (B:num) * ((n:num) + (m:num) + (n:num)) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; LEFT_ADD_DISTRIB; MULT_CLAUSES]),3,14;
        ((m:num) + (n:num)) * 3 * (B:num) =
        (B:num) * ((m:num) + (m:num) + (n:num)) +
        (B:num) * ((n:num) + (m:num) + (n:num)) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SYM (REWRITE_CONV [ARITH] (parse_term "1 + 1 + 1"))]),3,15;
        (dist:num#num->num)
        ((m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * ((m:num) + (m:num) + (n:num)) /\
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) * ((n:num) + (m:num) + (n:num)) [17]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
        (dist:num#num->num)
        ((m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) * ((m:num) + (m:num) + (n:num)) +
        (B:num) * ((n:num) + (m:num) + (n:num)) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LE_ADD2),3,17;
        (dist:num#num->num)
        ((m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((m:num) + (n:num)) * 3 * (B:num) [19] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "(m + n) * 3 * B = B * (m + m + n) + B * (n + m + n)")
  SUBST1_TAC),3,16,18;
        (dist:num#num->num)
        ((m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)) +
         (n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((m:num) + (n:num)) * 3 * (B:num) [20]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADD2)),3,19;
        (dist:num#num->num)
        (((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         ((m:num) + (n:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((m:num) + (n:num)) * 3 * (B:num) [21]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [RIGHT_ADD_DISTRIB]),3,20;
        ((m:num) + (n:num)) *
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((m:num) + (n:num)) * 3 * (B:num) [22]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIST_LMUL; LEFT_ADD_DISTRIB]),3,21;
        ~((m:num) + (n:num) = 0)
        ==> (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            3 * (B:num) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT (parse_term "(~a ==> b) <=> a \\/ b"); GSYM LE_MULT_LCANCEL]),3,22;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        3 * (B:num) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(m + n = 0)")),3,11,23;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        3 * (B:num) /\
        3 * (B:num) <=
        3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_ADD]),3,11,24;
        ?(n':num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (n':num) /\
            (n':num) <=
            3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0 [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "3 * B")),3,11,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,11,26;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m + n = 0")),3,5,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "3 * (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0")),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),2;
|miz}));;

let NADD_SUC = Miz3_inline.prove
 (`!x. ?B. !n. dist(fn x (SUC n),fn x n) <= B`,
  ("@binding:realax.ml:322:4:NADD_SUC:0", {miz|!(x:nadd).
    ?(B:num).
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd)
             ((SUC:num->num) (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (B:num) [1]
proof
  let x be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
            (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
           (B:num))
      ==> (?(B':num).
               !(n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((SUC:num->num) (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B':num)) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
                (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
               (B:num) [3];
    !(n:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((SUC:num->num) (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1 [4]
    proof
      let n be num;
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) ((n:num) + 1),
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1) <=
      (B:num) /\
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1,
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      (dest_nadd:nadd->num->num) (x:nadd) 1 [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIST_LADD_0; LE_REFL]),3;
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) ((n:num) + 1),
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1) +
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1,
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LE_ADD2),3,5;
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) ((SUC:num->num) (n:num)),
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1) +
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (x:nadd) 1,
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),3,6;
      ?(n':num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((SUC:num->num) (n:num)),
           (n':num)) +
          (dist:num#num->num)
          ((n':num),(dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          (B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(dest_nadd:nadd->num->num) (x:nadd) (n:num) +\n(dest_nadd:nadd->num->num) (x:nadd) 1")),3,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),3,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1")),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_ADDITIVE)),2;
|miz}));;

let NADD_DIST_LEMMA = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x (m + n),fn x m) <= B * n`,
  ("@binding:realax.ml:331:4:NADD_DIST_LEMMA:0", {miz|!(x:nadd).
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * (n:num) [1]
proof
  let x be nadd;
  !(B:num).
      (!(n:num).
           (dist:num#num->num)
           ((dest_nadd:nadd->num->num) (x:nadd)
            ((SUC:num->num) (n:num)),
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
           (B:num))
      ==> (?(B':num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) + (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                   (B':num) * (n:num)) [2]
  proof
    let B be num;
    assume !(n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd)
                ((SUC:num->num) (n:num)),
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
               (B:num) [3];
    !(m:num) (n:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (n:num) [4]
    proof
      let m be num;
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + 0),
       (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
      (B:num) * 0 [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; DIST_REFL; LE_0]),3;
      !(n:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          (B:num) * (n:num)
          ==> (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd)
               ((m:num) + (SUC:num->num) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
              (B:num) * (SUC:num->num) (n:num) [6]
      proof
        let n be num;
        assume (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
                (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * (n:num) [7];
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (((m:num) + (n:num)) + 1),
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))) <=
        (B:num) * 1 /\
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (n:num) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM ADD1; MULT_CLAUSES]),3,7;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (((m:num) + (n:num)) + 1),
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))) +
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * 1 + (B:num) * (n:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,7,8;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (((m:num) + (n:num)) + 1),
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))) +
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (n:num) + (B:num) * 1 [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),3,7,9;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd)
         ((SUC:num->num) ((m:num) + (n:num))),
         (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))) +
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (SUC:num->num) (n:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD1; LEFT_ADD_DISTRIB]),3,7,10;
        ?(n':num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd)
             ((SUC:num->num) ((m:num) + (n:num))),
             (n':num)) +
            (dist:num#num->num)
            ((n':num),(dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * (SUC:num->num) (n:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "(dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num))")),3,7,11;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd)
         ((SUC:num->num) ((m:num) + (n:num))),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (SUC:num->num) (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),3,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; DIST_REFL; LE_0]),3,7,13;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_SUC)),2;
|miz}));;

let NADD_DIST = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x m,fn x n) <= B * dist(m,n)`,
  ("@binding:realax.ml:342:4:NADD_DIST:0", {miz|!(x:nadd).
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (B:num) * (dist:num#num->num) ((m:num),(n:num)) [1]
proof
  let x be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
            (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B:num) * (n:num))
      ==> (?(B':num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B':num) * (dist:num#num->num) ((m:num),(n:num))) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
                (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * (n:num) [3];
    !(m:num) (n:num).
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) * (dist:num#num->num) ((m:num),(n:num)) [4]
    proof
      let m n be num;
      !(d:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
           (dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (d:num))) <=
          (B:num) * (dist:num#num->num) ((m:num),(m:num) + (d:num)) [5]
      proof
        let d be num;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (d:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * (dist:num#num->num) ((m:num) + (d:num),(m:num)) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIST_LADD_0]),3;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),3,6;
      (m:num) <= (n:num)
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          (B:num) * (dist:num#num->num) ((m:num),(n:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (ONCE_REWRITE_RULE [LE_EXISTS]))),3,5;
      !(d:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) ((n:num) + (d:num)),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          (B:num) * (dist:num#num->num) ((n:num) + (d:num),(n:num)) [8]
      proof
        let d be num;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) ((n:num) + (d:num)),
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) * (dist:num#num->num) ((n:num) + (d:num),(n:num)) [9]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIST_LADD_0]),3;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,9;
      (n:num) <= (m:num)
      ==> (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          (B:num) * (dist:num#num->num) ((m:num),(n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (ONCE_REWRITE_RULE [LE_EXISTS]))),3,8;
    qed by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES)),3,7,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num")
  (SPEC (parse_term "x:nadd") NADD_DIST_LEMMA)),2;
|miz}));;

let NADD_ALTMUL = Miz3_inline.prove
 (`!x y. ?A B. !n. dist(n * fn x (fn y n),fn x n * fn y n) <= A * n + B`,
  ("@binding:realax.ml:351:4:NADD_ALTMUL:0", {miz|!(x:nadd) (y:nadd).
    ?(A:num) (B:num).
        !(n:num).
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
             (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
            (A:num) * (n:num) + (B:num) [1]
proof
  let x y be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B:num) * ((m:num) + (n:num)))
      ==> (?(A:num) (B':num).
               !(n:num).
                   (dist:num#num->num)
                   ((n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd)
                    ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                   (A:num) * (n:num) + (B':num)) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)) [3];
    !(M:num) (L:num).
        (!(n:num).
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
             (M:num) * (n:num) + (L:num))
        ==> (?(A:num) (B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((n:num) *
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                     (A:num) * (n:num) + (B:num)) [4]
    proof
      let M L be num;
      assume !(n:num).
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                 (M:num) * (n:num) + (L:num) [5];
      !(n:num).
          (dist:num#num->num)
          ((n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
           (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
          ((B:num) * (1 + (M:num))) * (n:num) + (B:num) * (L:num) [6]
      proof
        let n be num;
        (B:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
        ((B:num) * (M:num)) * (n:num) + (B:num) * (L:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; GSYM MULT_ASSOC; LE_MULT_LCANCEL]),3,5;
        (B:num) * (n:num) +
        (B:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
        (((B:num) * 1) * (n:num) + ((B:num) * (M:num)) * (n:num)) +
        (B:num) * (L:num) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD_LCANCEL]),3,5,7;
        (B:num) *
        ((n:num) + (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
        ((B:num) * (1 + (M:num))) * (n:num) + (B:num) * (L:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB]),3,5,8;
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd)
         ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
         (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        (B:num) *
        ((n:num) + (dest_nadd:nadd->num->num) (y:nadd) (n:num)) /\
        (B:num) *
        ((n:num) + (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
        ((B:num) * (1 + (M:num))) * (n:num) + (B:num) * (L:num) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,9;
        ?(n':num).
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (n':num) /\
            (n':num) <=
            ((B:num) * (1 + (M:num))) * (n:num) + (B:num) * (L:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(B:num) * ((n:num) + (dest_nadd:nadd->num->num) (y:nadd) (n:num))")),3,5,10;
        (dist:num#num->num)
        ((n:num) *
         (dest_nadd:nadd->num->num) (x:nadd)
         ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
         (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
        ((B:num) * (1 + (M:num))) * (n:num) + (B:num) * (L:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) [MULT_SYM]),3,5,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "B * (1 + M)"; parse_term "B * L"]),3,5,6;
    (?(A:num) (B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
             (A:num) * (n:num) + (B:num))
    ==> (?(A:num) (B:num).
             !(n:num).
                 (dist:num#num->num)
                 ((n:num) *
                  (dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                  (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                 (A:num) * (n:num) + (B:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "M:num") (X_CHOOSE_TAC (parse_term "L:num")))),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "y:nadd") NADD_BOUND)),3,13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the equivalence relation and proof that it *is* one.        *)
(* ------------------------------------------------------------------------- *)

override_interface ("===",`(nadd_eq):nadd->nadd->bool`);;

let nadd_eq = new_definition
  `x === y <=> ?B. !n. dist(fn x n,fn y n) <= B`;;

let NADD_EQ_REFL = Miz3_inline.prove
 (`!x. x === x`,
  ("@binding:realax.ml:372:4:NADD_EQ_REFL:0", {miz|!(x:nadd). (nadd_eq:nadd->nadd->bool) (x:nadd) (x:nadd) [1]
proof
  let x be nadd;
qed by REWRITE_TAC [nadd_eq; DIST_REFL; LE_0];
|miz}));;

let NADD_EQ_SYM = Miz3_inline.prove
 (`!x y. x === y <=> y === x`,
  ("@binding:realax.ml:376:4:NADD_EQ_SYM:0", {miz|!(x:nadd) (y:nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) =
    (nadd_eq:nadd->nadd->bool) (y:nadd) (x:nadd) [1]
proof
  !(y:nadd) (x:nadd).
      (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) =
      (nadd_eq:nadd->nadd->bool) (y:nadd) (x:nadd) [2]
  proof
    let y x be nadd;
    (?(B:num).
     !(n:num).
         (dist:num#num->num)
         ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
          (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
         (B:num)) =
    (?(B:num).
     !(n:num).
         (dist:num#num->num)
         ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
          (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
         (B:num)) [3] by REFL_TAC;
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
             (B:num)) =
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
             (B:num)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [DIST_SYM]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_EQ_TRANS = Miz3_inline.prove
 (`!x y z. x === y /\ y === z ==> x === z`,
  ("@binding:realax.ml:381:4:NADD_EQ_TRANS:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) /\
    (nadd_eq:nadd->nadd->bool) (y:nadd) (z:nadd)
    ==> (nadd_eq:nadd->nadd->bool) (x:nadd) (z:nadd) [1]
proof
  !(y:nadd) (x:nadd) (z:nadd).
      (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (z:nadd)
      ==> (nadd_eq:nadd->nadd->bool) (x:nadd) (z:nadd) [2]
  proof
    let y x z be nadd;
    !(B2:num) (B1:num).
        (!(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
             (B2:num))
        ==> (!(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                 (B1:num))
        ==> (?(B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                      (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
                     (B:num)) [3]
    proof
      let B2 B1 be num;
      assume !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
                 (B2:num) [4];
      assume !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                 (B1:num) [5];
      !(n:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
          (B1:num) + (B2:num) [6]
      proof
        let n be num;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
        (B1:num) /\
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
        (B2:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
        (B1:num) + (B2:num) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),5,4,7;
        ?(n':num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) (n:num),(n':num)) +
            (dist:num#num->num)
            ((n':num),(dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
            (B1:num) + (B2:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(dest_nadd:nadd->num->num) (y:nadd) (n:num)")),5,4,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B1 + B2")),5,4,6;
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
             (B:num)) /\
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
             (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (z:nadd) (n:num)) <=
                 (B:num)) [10] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B1:num"))
     (X_CHOOSE_TAC (parse_term "B2:num")))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection of the natural numbers.                                         *)
(* ------------------------------------------------------------------------- *)

override_interface ("&",`nadd_of_num:num->nadd`);;

let nadd_of_num = new_definition
  `&k = afn(\n. k * n)`;;

let NADD_OF_NUM = Miz3_inline.prove
 (`!k. fn(&k) = \n. k * n`,
  ("@binding:realax.ml:399:4:NADD_OF_NUM:0", {miz|!(k:num).
    (dest_nadd:nadd->num->num) ((nadd_of_num:num->nadd) (k:num)) =
    (\(n:num). (k:num) * (n:num)) [1]
proof
  !(k:num).
      ?(B:num).
          !(m:num) (n:num).
              (dist:num#num->num)
              ((m:num) * (k:num) * (n:num),(n:num) * (k:num) * (m:num)) <=
              (B:num) * ((m:num) + (n:num)) [2]
    by REWRITE_TAC [DIST_REFL; LE_0; MULT_AC];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_of_num; GSYM nadd_rep; is_nadd]),2;
|miz}));;

let NADD_OF_NUM_WELLDEF = Miz3_inline.prove
 (`!m n. (m = n) ==> &m === &n`,
  ("@binding:realax.ml:404:4:NADD_OF_NUM_WELLDEF:0", {miz|!(m:num) (n:num).
    (m:num) = (n:num)
    ==> (nadd_eq:nadd->nadd->bool) ((nadd_of_num:num->nadd) (m:num))
        ((nadd_of_num:num->nadd) (n:num)) [1]
proof
  let m n be num;
  (nadd_eq:nadd->nadd->bool) ((nadd_of_num:num->nadd) (n:num))
  ((nadd_of_num:num->nadd) (n:num)) [2] by MATCH_ACCEPT_TAC NADD_EQ_REFL;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),2;
|miz}));;

let NADD_OF_NUM_EQ = Miz3_inline.prove
 (`!m n. (&m === &n) <=> (m = n)`,
  ("@binding:realax.ml:409:4:NADD_OF_NUM_EQ:0", {miz|!(m:num) (n:num).
    (nadd_eq:nadd->nadd->bool) ((nadd_of_num:num->nadd) (m:num))
    ((nadd_of_num:num->nadd) (n:num)) =
    (m:num) =
    (n:num) [1]
proof
  let m n be num;
  (?(B:num).
       !(n':num).
           (dist:num#num->num) ((m:num) * (n':num),(n:num) * (n':num)) <=
           (B:num))
  ==> (m:num) = (n:num) [2]
    by REWRITE_TAC [GSYM DIST_RMUL; BOUNDS_LINEAR_0; DIST_EQ_0];
  (nadd_eq:nadd->nadd->bool) ((nadd_of_num:num->nadd) (m:num))
  ((nadd_of_num:num->nadd) (n:num))
  ==> (m:num) = (n:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_OF_NUM]),2;
  (m:num) = (n:num)
  ==> (nadd_eq:nadd->nadd->bool) ((nadd_of_num:num->nadd) (m:num))
      ((nadd_of_num:num->nadd) (n:num)) [4]
    by REWRITE_TAC [NADD_OF_NUM_WELLDEF];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of (reflexive) ordering and the only special property needed.  *)
(* ------------------------------------------------------------------------- *)

override_interface ("<<=",`nadd_le:nadd->nadd->bool`);;

let nadd_le = new_definition
  `x <<= y <=> ?B. !n. fn x n <= fn y n + B`;;

let NADD_LE_WELLDEF_LEMMA = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' /\ x <<= y ==> x' <<= y'`,
  ("@binding:realax.ml:424:4:NADD_LE_WELLDEF_LEMMA:0", {miz|!(x:nadd) (x':nadd) (y:nadd) (y':nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) /\
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [1]
proof
  !(x:nadd) (y:nadd) (x':nadd) (y':nadd).
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) /\
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
      ==> (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [2]
  proof
    let x y x' y' be nadd;
    !(B1:num).
        (!(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (x':nadd) (n:num) + (B1:num)) /\
        (!(n:num).
             (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B1:num))
        ==> (?(B:num).
                 (!(n:num).
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                      (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
                      (B:num)) /\
                 (!(n:num).
                      (dest_nadd:nadd->num->num) (y':nadd) (n:num) <=
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                      (B:num))) /\
            (?(B:num).
                 !(n:num).
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                     (B:num))
        ==> (?(B:num).
                 !(n:num).
                     (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                     (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
                     (B:num)) [3]
    proof
      let B1 be num;
      assume (!(n:num).
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                  (dest_nadd:nadd->num->num) (x':nadd) (n:num) +
                  (B1:num)) /\
             (!(n:num).
                  (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                  (B1:num)) [4];
      !(B2:num).
          (!(n:num).
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B2:num)) /\
          (!(n:num).
               (dest_nadd:nadd->num->num) (y':nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B2:num))
          ==> (?(B:num).
                   !(n:num).
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                       (B:num))
          ==> (?(B:num).
                   !(n:num).
                       (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                       (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
                       (B:num)) [5]
      proof
        let B2 be num;
        assume (!(n:num).
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                    (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
                    (B2:num)) /\
               (!(n:num).
                    (dest_nadd:nadd->num->num) (y':nadd) (n:num) <=
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                    (B2:num)) [6];
        !(B:num).
            (!(n:num).
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
            ==> (?(B':num).
                     !(n:num).
                         (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                         (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
                         (B':num)) [7]
        proof
          let B be num;
          assume !(n:num).
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                     (B:num) [8];
          !(n:num).
              (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
              (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
              ((B2:num) + (B:num)) +
              (B1:num) [9]
          proof
            let n be num;
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <=
            ((dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B2:num)) +
            (B:num) [10]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_ADD_RCANCEL]),4,6,8;
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            ((dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B2:num)) +
            (B:num) [11]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP)),4,6,8,10;
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B1:num) <=
            (dest_nadd:nadd->num->num) (y':nadd) (n:num) +
            ((B2:num) + (B:num)) +
            (B1:num) [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL]),4,6,8,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) MATCH_MP_TAC LE_IMP) CONJUNCT2)),4,6,8,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(B2 + B) + B1")),4,6,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:num"))),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B2:num")) MP_TAC)),4,5;
    (?(B:num).
         (!(n:num).
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
              (dest_nadd:nadd->num->num) (x':nadd) (n:num) + (B:num)) /\
         (!(n:num).
              (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))) /\
    (?(B:num).
         (!(n:num).
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
              (dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B:num)) /\
         (!(n:num).
              (dest_nadd:nadd->num->num) (y':nadd) (n:num) <=
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))) /\
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                 (dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B:num)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B1:num")) MP_TAC)),3;
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (dest_nadd:nadd->num->num) (x':nadd) (n:num)) <=
             (B:num)) /\
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
             (B:num)) /\
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dest_nadd:nadd->num->num) (x':nadd) (n:num) <=
                 (dest_nadd:nadd->num->num) (y':nadd) (n:num) + (B:num)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DIST_LE_CASES; FORALL_AND_THM]),13;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; nadd_le]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_LE_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' ==> (x <<= y <=> x' <<= y')`,
  ("@binding:realax.ml:436:4:NADD_LE_WELLDEF:0", {miz|!(x:nadd) (x':nadd) (y:nadd) (y':nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) =
        (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [1]
proof
  !(x:nadd) (y:nadd) (x':nadd) (y':nadd).
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
      ==> (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd)
      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) =
          (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [2]
  proof
    let x y x' y' be nadd;
    assume (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) [3];
    assume (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) [4];
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [5]
    proof
      assume (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [6];
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) /\
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
      ?(x:nadd) (y:nadd).
          (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
          (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) /\
          (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:nadd"; parse_term "y:nadd"]),4,3,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_WELLDEF_LEMMA),4,3,6,8;
    (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [9]
    proof
      assume (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [10];
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) /\
      (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,10;
      (nadd_eq:nadd->nadd->bool) (x':nadd) (x:nadd) /\
      (nadd_eq:nadd->nadd->bool) (y':nadd) (y:nadd) /\
      (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [NADD_EQ_SYM]),4,3,10,11;
      ?(x':nadd) (y':nadd).
          (nadd_eq:nadd->nadd->bool) (x':nadd) (x:nadd) /\
          (nadd_eq:nadd->nadd->bool) (y':nadd) (y:nadd) /\
          (nadd_le:nadd->nadd->bool) (x':nadd) (y':nadd) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x':nadd"; parse_term "y':nadd"]),4,3,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_WELLDEF_LEMMA),4,3,10,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,5,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NADD_LE_REFL = Miz3_inline.prove
 (`!x. x <<= x`,
  ("@binding:realax.ml:445:4:NADD_LE_REFL:0", {miz|!(x:nadd). (nadd_le:nadd->nadd->bool) (x:nadd) (x:nadd) [1] by REWRITE_TAC [nadd_le; LE_ADD];
|miz}));;

let NADD_LE_TRANS = Miz3_inline.prove
 (`!x y z. x <<= y /\ y <<= z ==> x <<= z`,
  ("@binding:realax.ml:449:4:NADD_LE_TRANS:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) /\
    (nadd_le:nadd->nadd->bool) (y:nadd) (z:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd) [1]
proof
  !(y:nadd) (x:nadd) (z:nadd).
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) /\
      (nadd_le:nadd->nadd->bool) (y:nadd) (z:nadd)
      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd) [2]
  proof
    let y x z be nadd;
    !(B1:num).
        (!(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num))
        ==> (?(B:num).
                 !(n:num).
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                     (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
                     (B:num))
        ==> (?(B:num).
                 !(n:num).
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                     (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
                     (B:num)) [3]
    proof
      let B1 be num;
      assume !(n:num).
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) [4];
      !(B2:num).
          (!(n:num).
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (z:nadd) (n:num) + (B2:num))
          ==> (?(B:num).
                   !(n:num).
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
                       (B:num)) [5]
      proof
        let B2 be num;
        assume !(n:num).
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
                   (B2:num) [6];
        !(n:num).
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
            (B2:num) +
            (B1:num) [7]
        proof
          let n be num;
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) <=
          (dest_nadd:nadd->num->num) (z:nadd) (n:num) +
          (B2:num) +
          (B1:num) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL]),4,6;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP)),4,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B2 + B1")),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B2:num"))),4,5;
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) /\
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (z:nadd) (n:num) + (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                 (dest_nadd:nadd->num->num) (z:nadd) (n:num) + (B:num)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B1:num")) MP_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_LE_ANTISYM = Miz3_inline.prove
 (`!x y. x <<= y /\ y <<= x <=> (x === y)`,
  ("@binding:realax.ml:458:4:NADD_LE_ANTISYM:0", {miz|!(x:nadd) (y:nadd).
    ((nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) /\
     (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)) =
    (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) [1]
proof
  let x y be nadd;
  !(B2:num) (B1:num).
      (!(n:num).
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B2:num))
      ==> (!(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num))
      ==> (?(B:num).
               !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B:num) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B:num)) [2]
  proof
    let B2 B1 be num;
    assume !(n:num).
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B2:num) [3];
    assume !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) [4];
    !(n:num).
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
        (B1:num) +
        (B2:num) /\
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
        (B1:num) +
        (B2:num) [5]
    proof
      let n be num;
      (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) <=
      (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) + (B2:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL; LE_ADD; LE_ADDR]),4,3;
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B1:num) + (B2:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP)),4,3,6;
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B2:num) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B1:num) + (B2:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL; LE_ADD; LE_ADDR]),4,3;
      (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B1:num) + (B2:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP)),4,3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B1 + B2")),4,3,5;
  (?(B:num).
       !(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) /\
  (?(B:num).
       !(n:num).
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))
  ==> (?(B:num).
           !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num)) [10] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B1:num"))
     (X_CHOOSE_TAC (parse_term "B2:num")))),2;
  !(B:num).
      (!(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))
      ==> (?(B':num).
               !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B':num)) /\
          (?(B':num).
               !(n:num).
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B':num)) [11]
  proof
    let B be num;
    assume !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num) [12];
    !(n:num).
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) [13]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
    ?(B:num).
        !(n:num).
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),12,13;
    !(n:num).
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num) [15]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
    ?(B:num).
        !(n:num).
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),12,15;
  qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),12,14,16;
  (?(B:num).
       !(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))
  ==> (?(B:num).
           !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) /\
      (?(B:num).
           !(n:num).
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:num"))),11;
  ((?(B:num).
        !(n:num).
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) /\
   (?(B:num).
        !(n:num).
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))) =
  (?(B:num).
       !(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num)) [18]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),10,17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; nadd_eq; DIST_LE_CASES]),18;
|miz}));;

let NADD_LE_TOTAL_LEMMA = Miz3_inline.prove
 (`!x y. ~(x <<= y) ==> !B. ?n. ~(n = 0) /\ fn y n + B < fn x n`,
  ("@binding:realax.ml:470:4:NADD_LE_TOTAL_LEMMA:0", {miz|!(x:nadd) (y:nadd).
    ~(nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (!(B:num).
             ?(n:num).
                 ~((n:num) = 0) /\
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [1]
proof
  !(y:nadd) (x:nadd).
      ~(nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
      ==> (!(B:num).
               ?(n:num).
                   ~((n:num) = 0) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [2]
  proof
    let y x be nadd;
    (!(B:num).
         ?(n:num).
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
             (dest_nadd:nadd->num->num) (x:nadd) (n:num))
    ==> (!(B:num).
             ?(n:num).
                 ~((n:num) = 0) /\
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [3]
    proof
      assume !(B:num).
                 ?(n:num).
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                     (B:num) <
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) [4];
      let B be num;
      !(n:num).
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          (B:num) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 <
          (dest_nadd:nadd->num->num) (x:nadd) (n:num)
          ==> (?(n':num).
                   ~((n':num) = 0) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n':num) +
                   (B:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num)) [5]
      proof
        let n be num;
        assume (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
               (B:num) +
               (dest_nadd:nadd->num->num) (x:nadd) 0 <
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) [6];
        (n:num) = 0
        ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
            (B:num) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)
        ==> ~((n:num) = 0) /\
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [7]
        proof
          assume (n:num) = 0 [8];
        qed
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_LT; ADD_ASSOC; LE_ADDR]),8;
        ~((n:num) = 0)
        ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
            (B:num) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)
        ==> ~((n:num) = 0) /\
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [9]
        proof
          assume ~((n:num) = 0) [10];
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <=
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 [11]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_ASSOC; LE_ADD]),10;
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)
          ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
              ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
              (dest_nadd:nadd->num->num) (x:nadd) 0 [12]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MATCH_MP_TAC LE_IMP)),10,11;
          ~((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num))
          ==> ~(((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
                (dest_nadd:nadd->num->num) (x:nadd) 0 <
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [13]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LT]),10,12;
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 <
          (dest_nadd:nadd->num->num) (x:nadd) (n:num)
          ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [14]
            by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),10,13;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_LT; ADD_ASSOC; LE_ADDR]),10,14;
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
        (B:num) +
        (dest_nadd:nadd->num->num) (x:nadd) 0 <
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)
        ==> ~((n:num) = 0) /\
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [15]
          by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),7,9;
        ~((n:num) = 0) /\
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,15;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),6,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "n:num"))
     (SPEC (parse_term "(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0")))),4,5;
    (!(B:num).
         ?(n:num).
             ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)))
    ==> (!(B:num).
             ?(n:num).
                 ~((n:num) = 0) /\
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_LE]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; NOT_FORALL_THM; NOT_EXISTS_THM]),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_LE_TOTAL = Miz3_inline.prove
 (`!x y. x <<= y \/ y <<= x`,
  ("@binding:realax.ml:480:4:NADD_LE_TOTAL:0", {miz|!(x:nadd) (y:nadd).
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) \/
    (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd) [1]
proof
  !(y:nadd) (x:nadd).
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) \/
      (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd) [2]
  proof
    let y x be nadd;
    !(B1:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
             (B1:num) * ((m:num) + (n:num)))
        ==> ~ ~((nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) \/
                (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)) [3]
    proof
      let B1 be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                 (B1:num) * ((m:num) + (n:num)) [4];
      !(B2:num).
          (!(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
               (B2:num) * ((m:num) + (n:num)))
          ==> ~ ~((nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) \/
                  (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)) [5]
      proof
        let B2 be num;
        assume !(m:num) (n:num).
                   (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                    (n:num) *
                    (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                   (B2:num) * ((m:num) + (n:num)) [6];
        !(n:num) (m:num).
            (~((n:num) = 0) /\
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
             (B1:num) +
             (B2:num) <
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
            ~((m:num) = 0) /\
            (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
            (B1:num) +
            (B2:num) <
            (dest_nadd:nadd->num->num) (y:nadd) (m:num)
            ==> (F:bool) [7]
        proof
          let n m be num;
          (!(m':num) (n':num).
               (m':num) * (dest_nadd:nadd->num->num) (y:nadd) (n':num) <=
               (n':num) * (dest_nadd:nadd->num->num) (y:nadd) (m':num) +
               (B2:num) * ((m':num) + (n':num)) /\
               (n':num) * (dest_nadd:nadd->num->num) (y:nadd) (m':num) <=
               (m':num) * (dest_nadd:nadd->num->num) (y:nadd) (n':num) +
               (B2:num) * ((m':num) + (n':num)))
          ==> (!(m':num) (n':num).
                   (m':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num) <=
                   (n':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m':num) +
                   (B1:num) * ((m':num) + (n':num)) /\
                   (n':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m':num) <=
                   (m':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num) +
                   (B1:num) * ((m':num) + (n':num)))
          ==> (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
              (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
              (B1:num) * ((m:num) + (n:num)) [8]
          proof
            assume !(m:num) (n:num).
                       (m:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                       (n:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (m:num) +
                       (B2:num) * ((m:num) + (n:num)) /\
                       (n:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                       (B2:num) * ((m:num) + (n:num)) [9];
            assume !(m:num) (n:num).
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                       (B1:num) * ((m:num) + (n:num)) /\
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                       (B1:num) * ((m:num) + (n:num)) [10];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
          (B1:num) * ((m:num) + (n:num)) [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES])),4,6,8;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
          ((m:num) + (n:num)) * (B1:num) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [MULT_SYM]),4,6,11;
          (!(m':num) (n':num).
               (m':num) * (dest_nadd:nadd->num->num) (y:nadd) (n':num) <=
               (n':num) * (dest_nadd:nadd->num->num) (y:nadd) (m':num) +
               (B2:num) * ((m':num) + (n':num)) /\
               (n':num) * (dest_nadd:nadd->num->num) (y:nadd) (m':num) <=
               (m':num) * (dest_nadd:nadd->num->num) (y:nadd) (n':num) +
               (B2:num) * ((m':num) + (n':num)))
          ==> (!(m':num) (n':num).
                   (m':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num) <=
                   (n':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m':num) +
                   (B1:num) * ((m':num) + (n':num)) /\
                   (n':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m':num) <=
                   (m':num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num) +
                   (B1:num) * ((m':num) + (n':num)))
          ==> (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
              (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (B2:num) * ((m:num) + (n:num)) [13]
          proof
            assume !(m:num) (n:num).
                       (m:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
                       (n:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (m:num) +
                       (B2:num) * ((m:num) + (n:num)) /\
                       (n:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                       (B2:num) * ((m:num) + (n:num)) [14];
            assume !(m:num) (n:num).
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                       (B1:num) * ((m:num) + (n:num)) /\
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                       (B1:num) * ((m:num) + (n:num)) [15];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,14;
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          (B2:num) * ((m:num) + (n:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES])),4,6,13;
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          ((m:num) + (n:num)) * (B2:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [MULT_SYM]),4,6,16;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
          ((m:num) + (n:num)) * (B1:num) /\
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          ((m:num) + (n:num)) * (B2:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,12,17;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
          (m:num) * (B1:num) +
          (n:num) * (B1:num) /\
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          (m:num) * (B2:num) +
          (n:num) * (B2:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB]),4,6,18;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          ((n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (m:num) * (B1:num) +
           (n:num) * (B1:num)) +
          (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          (m:num) * (B2:num) +
          (n:num) * (B2:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),4,6,19;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
           (m:num) * (B1:num) +
           (m:num) * (B2:num)) +
          (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
          (n:num) * (B1:num) +
          (n:num) * (B2:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC
     (parse_term "(a + b + c) + (d + e + f) = (d + b + e) + (a + c + f)")]),4,6,20;
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
          (m:num) *
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
           (B1:num) +
           (B2:num)) +
          (n:num) *
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (B1:num) +
           (B2:num)) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB]),4,6,21;
          (m:num) *
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
           (B1:num) +
           (B2:num)) +
          (n:num) *
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
           (B1:num) +
           (B2:num)) <
          (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)
          ==> (F:bool) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_LT]),4,6,22;
          ~((m:num) *
            ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
             (B1:num) +
             (B2:num)) <
            (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) /\
            (n:num) *
            ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
             (B1:num) +
             (B2:num)) <
            (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP LT_ADD2))),4,6,23;
          ~(~((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
              (m:num) *
              ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
               (B1:num) +
               (B2:num))) /\
            ~((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
              (n:num) *
              ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
               (B1:num) +
               (B2:num)))) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_LE]),4,6,24;
          ~((m:num) = 0 \/
            ~((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (B1:num) +
              (B2:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num))) /\
          ~((n:num) = 0 \/
            ~((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
              (B1:num) +
              (B2:num) <
              (dest_nadd:nadd->num->num) (y:nadd) (m:num)))
          ==> (F:bool) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_LT; GSYM LE_MULT_LCANCEL]),4,6,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ITAUT
           (parse_term
              "(~a /\\ b) /\\ (~c /\\ d) ==> ~(c \\/ ~b) /\\ ~(a \\/ ~d)"))))),4,6,26;
        ~(?(n:num) (n':num).
              (~((n':num) = 0) /\
               (dest_nadd:nadd->num->num) (y:nadd) (n':num) +
               (B1:num) +
               (B2:num) <
               (dest_nadd:nadd->num->num) (x:nadd) (n':num)) /\
              ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
              (B1:num) +
              (B2:num) <
              (dest_nadd:nadd->num->num) (y:nadd) (n:num)) [27] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "m:num")
     (X_CHOOSE_THEN (parse_term "n:num") MP_TAC))),4,6,7;
        ~(?(n:num).
              (?(n':num).
                   ~((n':num) = 0) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n':num) +
                   (B1:num) +
                   (B2:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (n':num)) /\
              ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
              (B1:num) +
              (B2:num) <
              (dest_nadd:nadd->num->num) (y:nadd) (n:num)) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),4,6,27;
        (?(n:num).
             ~((n:num) = 0) /\
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
             (B1:num) +
             (B2:num) <
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
        (?(n:num).
             ~((n:num) = 0) /\
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (B1:num) +
             (B2:num) <
             (dest_nadd:nadd->num->num) (y:nadd) (n:num))
        ==> (F:bool) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),4,6,28;
        ~(!(B:num).
              (?(n:num).
                   ~((n:num) = 0) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
              (?(n:num).
                   ~((n:num) = 0) /\
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B:num) <
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "B1 + B2")))),4,6,29;
        (!(B:num).
             ?(n:num).
                 ~((n:num) = 0) /\
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
        (!(B:num).
             ?(n:num).
                 ~((n:num) = 0) /\
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num) <
                 (dest_nadd:nadd->num->num) (y:nadd) (n:num))
        ==> (F:bool) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),4,6,30;
        ~(~(nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) /\
          ~(nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)) [32] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o)
     ((o) ((o) MP_TAC (end_itlist CONJ)) (map (MATCH_MP NADD_LE_TOTAL_LEMMA)))
     CONJUNCTS)),4,6,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (PURE_ONCE_REWRITE_TAC [DE_MORGAN_THM]),4,6,32;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "B2:num") (SPEC (parse_term "y:nadd") NADD_CAUCHY)),4,5;
    ~ ~((nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) \/
        (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)) [33]
      by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B1:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "a <=> ~ ~ a")]),33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_ARCH = Miz3_inline.prove
 (`!x. ?n. x <<= &n`,
  ("@binding:realax.ml:502:4:NADD_ARCH:0", {miz|!(x:nadd).
    ?(n:num).
        (nadd_le:nadd->nadd->bool) (x:nadd)
        ((nadd_of_num:num->nadd) (n:num)) [1] by REWRITE_TAC [nadd_le; NADD_OF_NUM; NADD_BOUND];
|miz}));;

let NADD_OF_NUM_LE = Miz3_inline.prove
 (`!m n. (&m <<= &n) <=> m <= n`,
  ("@binding:realax.ml:506:4:NADD_OF_NUM_LE:0", {miz|!(m:num) (n:num).
    (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) (m:num))
    ((nadd_of_num:num->nadd) (n:num)) =
    ((m:num) <= (n:num)) [1]
proof
  let m n be num;
  (?(B:num).
       !(n':num). (m:num) * (n':num) <= (n:num) * (n':num) + (B:num)) =
  ((m:num) <= (n:num)) [2] by REWRITE_TAC [BOUNDS_LINEAR];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; NADD_OF_NUM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Addition.                                                                 *)
(* ------------------------------------------------------------------------- *)

override_interface ("++",`nadd_add:nadd->nadd->nadd`);;

let nadd_add = new_definition
  `x ++ y = afn(\n. fn x n + fn y n)`;;

let NADD_ADD = Miz3_inline.prove
 (`!x y. fn(x ++ y) = \n. fn x n + fn y n`,
  ("@binding:realax.ml:520:4:NADD_ADD:0", {miz|!(x:nadd) (y:nadd).
    (dest_nadd:nadd->num->num)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd)) =
    (\(n:num).
         (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
         (dest_nadd:nadd->num->num) (y:nadd) (n:num)) [1]
proof
  let x y be nadd;
  !(B1:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
           (B1:num) * ((m:num) + (n:num)))
      ==> (?(B:num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((m:num) *
                    ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                    (n:num) *
                    ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                     (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                   (B:num) * ((m:num) + (n:num))) [2]
  proof
    let B1 be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
               (B1:num) * ((m:num) + (n:num)) [3];
    !(B2:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
             (B2:num) * ((m:num) + (n:num)))
        ==> (?(B:num).
                 !(m:num) (n:num).
                     (dist:num#num->num)
                     ((m:num) *
                      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                       (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                      (n:num) *
                      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                       (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                     (B:num) * ((m:num) + (n:num))) [4]
    proof
      let B2 be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                  (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                 (B2:num) * ((m:num) + (n:num)) [5];
      !(m:num) (n:num).
          (dist:num#num->num)
          ((m:num) *
           ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
            (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
            (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          ((B1:num) + (B2:num)) * ((m:num) + (n:num)) [6]
      proof
        let m n be num;
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
        (B1:num) * ((m:num) + (n:num)) /\
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
        (B2:num) * ((m:num) + (n:num)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,5;
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
        (B1:num) * ((m:num) + (n:num)) + (B2:num) * ((m:num) + (n:num)) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,5,7;
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
        ((B1:num) + (B2:num)) * ((m:num) + (n:num)) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),3,5,8;
        (dist:num#num->num)
        ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
         (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
         (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
        ((B1:num) + (B2:num)) * ((m:num) + (n:num)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADD2)),3,5,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB]),3,5,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B1 + B2")),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "B2:num") (SPEC (parse_term "y:nadd") NADD_CAUCHY)),3,4;
  ?(B:num).
      !(m:num) (n:num).
          (dist:num#num->num)
          ((m:num) *
           ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
            (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           ((dest_nadd:nadd->num->num) (x:nadd) (m:num) +
            (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (B:num) * ((m:num) + (n:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B1:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_add; GSYM nadd_rep; is_nadd]),11;
|miz}));;

let NADD_ADD_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' ==> (x ++ y === x' ++ y')`,
  ("@binding:realax.ml:531:4:NADD_ADD_WELLDEF:0", {miz|!(x:nadd) (x':nadd) (y:nadd) (y':nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
    ==> (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
        ((nadd_add:nadd->nadd->nadd) (x':nadd) (y':nadd)) [1]
proof
  !(x:nadd) (y:nadd) (x':nadd) (y':nadd).
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
      ==> (nadd_eq:nadd->nadd->bool)
          ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
          ((nadd_add:nadd->nadd->nadd) (x':nadd) (y':nadd)) [2]
  proof
    let x y x' y' be nadd;
    !(B2:num) (B1:num).
        (!(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
             (B2:num))
        ==> (!(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (x':nadd) (n:num)) <=
                 (B1:num))
        ==> (?(B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                      (dest_nadd:nadd->num->num) (x':nadd) (n:num) +
                      (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
                     (B:num)) [3]
    proof
      let B2 B1 be num;
      assume !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
                 (B2:num) [4];
      assume !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (x':nadd) (n:num)) <=
                 (B1:num) [5];
      !(n:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
           (dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (dest_nadd:nadd->num->num) (x':nadd) (n:num) +
           (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
          (B1:num) + (B2:num) [6]
      proof
        let n be num;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (dest_nadd:nadd->num->num) (x':nadd) (n:num)) <=
        (B1:num) /\
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
        (B2:num) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
         (dest_nadd:nadd->num->num) (x':nadd) (n:num)) +
        (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
         (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
        (B1:num) + (B2:num) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),5,4,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADD2)),5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B1 + B2")),5,4,6;
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (dest_nadd:nadd->num->num) (x':nadd) (n:num)) <=
             (B:num)) /\
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
             (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                  (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (x':nadd) (n:num) +
                  (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
                 (B:num)) [9] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "B1:num"))
     (X_CHOOSE_TAC (parse_term "B2:num")))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_ADD]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic properties of addition.                                             *)
(* ------------------------------------------------------------------------- *)

let NADD_ADD_SYM = Miz3_inline.prove
 (`!x y. (x ++ y) === (y ++ x)`,
  ("@binding:realax.ml:544:4:NADD_ADD_SYM:0", {miz|!(x:nadd) (y:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
    ((nadd_add:nadd->nadd->nadd) (y:nadd) (x:nadd)) [1]
proof
  !(y:nadd) (x:nadd).
      (nadd_eq:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (x:nadd)) [2]
  proof
    let y x be nadd;
    (nadd_eq:nadd->nadd->bool)
    ((mk_nadd:(num->num)->nadd)
    (\(n:num).
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
     (dest_nadd:nadd->num->num) (y:nadd) (n:num)))
    ((mk_nadd:(num->num)->nadd)
    (\(n:num).
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
     (dest_nadd:nadd->num->num) (y:nadd) (n:num))) [3]
      by REWRITE_TAC [NADD_EQ_REFL];
    (nadd_eq:nadd->nadd->bool)
    ((mk_nadd:(num->num)->nadd)
    (\(n:num).
         (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
         (dest_nadd:nadd->num->num) (y:nadd) (n:num)))
    ((mk_nadd:(num->num)->nadd)
    (\(n:num).
         (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
         (dest_nadd:nadd->num->num) (x:nadd) (n:num))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [ADD_SYM]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_add]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. (x ++ (y ++ z)) === ((x ++ y) ++ z)`,
  ("@binding:realax.ml:550:4:NADD_ADD_ASSOC:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) (x:nadd)
    ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)))
    ((nadd_add:nadd->nadd->nadd)
     ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
    (z:nadd)) [1]
proof
  let x y z be nadd;
  (nadd_eq:nadd->nadd->bool)
  ((mk_nadd:(num->num)->nadd)
  (\(n:num).
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num)
       ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd))
       (n:num)))
  ((mk_nadd:(num->num)->nadd)
  (\(n:num).
       (dest_nadd:nadd->num->num)
       ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
       (n:num) +
       (dest_nadd:nadd->num->num) (z:nadd) (n:num))) [2]
    by REWRITE_TAC [NADD_ADD; ADD_ASSOC; NADD_EQ_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [nadd_add]),2;
|miz}));;

let NADD_ADD_LID = Miz3_inline.prove
 (`!x. (&0 ++ x) === x`,
  ("@binding:realax.ml:555:4:NADD_ADD_LID:0", {miz|!(x:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 0) (x:nadd))
    (x:nadd) [1]
proof
  let x be nadd;
  ?(B:num).
      !(n:num).
          (dist:num#num->num)
          (0 * (n:num) + (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          (B:num) [2]
    by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; DIST_REFL; LE_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_ADD; NADD_OF_NUM]),2;
|miz}));;

let NADD_ADD_LCANCEL = Miz3_inline.prove
 (`!x y z. (x ++ y) === (x ++ z) ==> y === z`,
  ("@binding:realax.ml:560:4:NADD_ADD_LCANCEL:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (z:nadd))
    ==> (nadd_eq:nadd->nadd->bool) (y:nadd) (z:nadd) [1]
proof
  let x y z be nadd;
qed by REWRITE_TAC [nadd_eq; NADD_ADD; DIST_LADD];
|miz}));;

let NADD_LE_ADD = Miz3_inline.prove
 (`!x y. x <<= (x ++ y)`,
  ("@binding:realax.ml:564:4:NADD_LE_ADD:0", {miz|!(x:nadd) (y:nadd).
    (nadd_le:nadd->nadd->bool) (x:nadd)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd)) [1]
proof
  let x y be nadd;
  !(n:num).
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
      0 [2] by REWRITE_TAC [ADD_CLAUSES; LE_ADD];
  ?(B:num).
      !(n:num).
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((dest_nadd:nadd->num->num) (x:nadd) (n:num) +
           (dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
          (B:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; NADD_ADD]),3;
|miz}));;

let NADD_LE_EXISTS = Miz3_inline.prove
 (`!x y. x <<= y ==> ?d. y === x ++ d`,
  ("@binding:realax.ml:569:4:NADD_LE_EXISTS:0", {miz|!(x:nadd) (y:nadd).
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (?(d:nadd).
             (nadd_eq:nadd->nadd->bool) (y:nadd)
             ((nadd_add:nadd->nadd->nadd) (x:nadd) (d:nadd))) [1]
proof
  !(y:nadd) (x:nadd).
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
      ==> (?(d:nadd).
               (nadd_eq:nadd->nadd->bool) (y:nadd)
               ((nadd_add:nadd->nadd->nadd) (x:nadd) (d:nadd))) [2]
  proof
    let y x be nadd;
    !(B:num).
        (!(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
        ==> (?(d:nadd).
                 (nadd_eq:nadd->nadd->bool) (y:nadd)
                 ((nadd_add:nadd->nadd->nadd) (x:nadd) (d:nadd))) [3]
    proof
      let B be num;
      !(d:num->num).
          (!(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
               (d:num->num) (n:num) =
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
          ==> (?(d':nadd).
                   (nadd_eq:nadd->nadd->bool) (y:nadd)
                   ((nadd_add:nadd->nadd->nadd) (x:nadd) (d':nadd))) [4]
      proof
        let d be num->num;
        assume !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (d:num->num) (n:num) =
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B:num) [5];
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (dest_nadd:nadd->num->num)
             ((mk_nadd:(num->num)->nadd) (d:num->num))
             (n:num)) <=
            (B:num) [6]
        proof
          let n be num;
          !(B1:num).
              (!(m:num) (n:num).
                   (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                   (B1:num) * ((m:num) + (n:num)))
              ==> (?(B:num).
                       !(m:num) (n:num).
                           (dist:num#num->num)
                           ((m:num) * (d:num->num) (n:num),
                            (n:num) * (d:num->num) (m:num)) <=
                           (B:num) * ((m:num) + (n:num))) [7]
          proof
            let B1 be num;
            assume !(m:num) (n:num).
                       (dist:num#num->num)
                       ((m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                       (B1:num) * ((m:num) + (n:num)) [8];
            !(B2:num).
                (!(m:num) (n:num).
                     (dist:num#num->num)
                     ((m:num) *
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                      (n:num) *
                      (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                     (B2:num) * ((m:num) + (n:num)))
                ==> (?(B:num).
                         !(m:num) (n:num).
                             (dist:num#num->num)
                             ((m:num) * (d:num->num) (n:num),
                              (n:num) * (d:num->num) (m:num)) <=
                             (B:num) * ((m:num) + (n:num))) [9]
            proof
              let B2 be num;
              assume !(m:num) (n:num).
                         (dist:num#num->num)
                         ((m:num) *
                          (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                          (n:num) *
                          (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                         (B2:num) * ((m:num) + (n:num)) [10];
              !(m:num) (n:num).
                  (dist:num#num->num)
                  ((m:num) * (d:num->num) (n:num),
                   (n:num) * (d:num->num) (m:num)) <=
                  ((B1:num) + (B2:num) + (B:num)) * ((m:num) + (n:num)) [11]
              proof
                let m n be num;
                (dist:num#num->num)
                ((B:num) * (m:num),(B:num) * (n:num)) <=
                (B:num) * ((m:num) + (n:num)) [12]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [GSYM DIST_LMUL; DIST_ADDBOUND; LE_MULT_LCANCEL]),5,8,10;
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                (B:num) * ((m:num) + (n:num)) [13]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),5,8,10,12;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                (B2:num) * ((m:num) + (n:num)) /\
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                (B:num) * ((m:num) + (n:num)) [14]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,10,13;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
                (B2:num) * ((n:num) + (m:num)) /\
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                (B:num) * ((n:num) + (m:num)) [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,8,10,14;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                (B2:num) * ((n:num) + (m:num)) +
                (B:num) * ((n:num) + (m:num)) [16]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),5,8,10,15;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                (B:num) * ((n:num) + (m:num)) +
                (B2:num) * ((n:num) + (m:num)) [17]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),5,8,10,16;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (B:num),(n:num) * (B:num)) <=
                ((B:num) + (B2:num)) * ((n:num) + (m:num)) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),5,8,10,17;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                 (m:num) * (B:num),
                 (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) +
                 (n:num) * (B:num)) <=
                ((B:num) + (B2:num)) * ((n:num) + (m:num)) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADD2)),5,8,10,18;
                (dist:num#num->num)
                ((m:num) *
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                  (B:num)),
                 (n:num) *
                 ((dest_nadd:nadd->num->num) (y:nadd) (m:num) +
                  (B:num))) <=
                ((B:num) + (B2:num)) * ((n:num) + (m:num)) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB]),5,8,10,19;
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                 (m:num) * (d:num->num) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                 (n:num) * (d:num->num) (m:num)) <=
                ((B:num) + (B2:num)) * ((n:num) + (m:num)) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB]),5,8,10,20;
                (dist:num#num->num)
                ((m:num) * (d:num->num) (n:num) +
                 (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (d:num->num) (m:num) +
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                ((B2:num) + (B:num)) * ((m:num) + (n:num)) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,8,10,21;
                (dist:num#num->num)
                ((m:num) * (d:num->num) (n:num) +
                 (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (d:num->num) (m:num) +
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                ((B2:num) + (B:num)) * ((m:num) + (n:num)) /\
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                (B1:num) * ((m:num) + (n:num)) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,10,22;
                (dist:num#num->num)
                ((m:num) * (d:num->num) (n:num) +
                 (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (d:num->num) (m:num) +
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                ((B2:num) + (B:num)) * ((m:num) + (n:num)) +
                (B1:num) * ((m:num) + (n:num)) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),5,8,10,23;
                (dist:num#num->num)
                ((m:num) * (d:num->num) (n:num) +
                 (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (d:num->num) (m:num) +
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                (B1:num) * ((m:num) + (n:num)) +
                ((B2:num) + (B:num)) * ((m:num) + (n:num)) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [ADD_SYM]),5,8,10,24;
                (dist:num#num->num)
                ((m:num) * (d:num->num) (n:num) +
                 (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (d:num->num) (m:num) +
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                (dist:num#num->num)
                ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                ((B1:num) + (B2:num) + (B:num)) * ((m:num) + (n:num)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [RIGHT_ADD_DISTRIB]),5,8,10,25;
                ?(n':num) (q:num).
                    (dist:num#num->num)
                    ((m:num) * (d:num->num) (n:num) + (n':num),
                     (n:num) * (d:num->num) (m:num) + (q:num)) +
                    (dist:num#num->num) ((n':num),(q:num)) <=
                    ((B1:num) + (B2:num) + (B:num)) *
                    ((m:num) + (n:num)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)";
  parse_term "(n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)"]),5,8,10,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_ADD2_REV)),5,8,10,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "B1 + (B2 + B)")),5,8,10,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_CHOOSE_TAC (parse_term "B2:num") (SPEC (parse_term "y:nadd") NADD_CAUCHY)),5,8,9;
          ?(B:num).
              !(m:num) (n:num).
                  (dist:num#num->num)
                  ((m:num) * (d:num->num) (n:num),
                   (n:num) * (d:num->num) (m:num)) <=
                  (B:num) * ((m:num) + (n:num)) [28]
            by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "B1:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),5,7;
          (dest_nadd:nadd->num->num)
          ((mk_nadd:(num->num)->nadd) (d:num->num)) =
          (d:num->num) [29]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM nadd_rep; is_nadd]),5,28;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
           (d:num->num) (n:num)) <=
          (B:num) [30]
            by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIST_RADD_0; LE_REFL]),5;
        qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(dest_nadd:nadd->num->num) ((mk_nadd:(num->num)->nadd) (d:num->num)) =\n(d:num->num)")
  SUBST1_TAC),5,29,30;
        ?(B:num).
            !(n:num).
                (dist:num#num->num)
                ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                 (dest_nadd:nadd->num->num)
                 ((mk_nadd:(num->num)->nadd) (d:num->num))
                 (n:num)) <=
                (B:num) [31]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),5,6;
        (nadd_eq:nadd->nadd->bool) (y:nadd)
        ((nadd_add:nadd->nadd->nadd) (x:nadd)
        ((mk_nadd:(num->num)->nadd) (d:num->num))) [32]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nadd_eq; NADD_ADD]),5,31;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(mk_nadd:(num->num)->nadd) (d:num->num)")),5,32;
      (?(d:num->num).
           !(n:num).
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) =
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
               (d:num->num) (n:num))
      ==> (?(d:nadd).
               (nadd_eq:nadd->nadd->bool) (y:nadd)
               ((nadd_add:nadd->nadd->nadd) (x:nadd) (d:nadd))) [33]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num->num") ((o) ASSUME_TAC GSYM))),4;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS; SKOLEM_THM]),33;
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num))
    ==> (?(d:nadd).
             (nadd_eq:nadd->nadd->bool) (y:nadd)
             ((nadd_add:nadd->nadd->nadd) (x:nadd) (d:nadd))) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:num") MP_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le]),34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_OF_NUM_ADD = Miz3_inline.prove
 (`!m n. &m ++ &n === &(m + n)`,
  ("@binding:realax.ml:597:4:NADD_OF_NUM_ADD:0", {miz|!(m:num) (n:num).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (m:num))
    ((nadd_of_num:num->nadd) (n:num)))
    ((nadd_of_num:num->nadd) ((m:num) + (n:num))) [1]
proof
  !(m:num) (n:num).
      ?(B:num).
          !(n':num).
              (dist:num#num->num)
              ((m:num) * (n':num) + (n:num) * (n':num),
               ((m:num) + (n:num)) * (n':num)) <=
              (B:num) [2]
    by REWRITE_TAC [RIGHT_ADD_DISTRIB; DIST_REFL; LE_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_OF_NUM; NADD_ADD]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

override_interface ("**",`nadd_mul:nadd->nadd->nadd`);;

let nadd_mul = new_definition
  `x ** y = afn(\n. fn x (fn y n))`;;

let NADD_MUL = Miz3_inline.prove
 (`!x y. fn(x ** y) = \n. fn x (fn y n)`,
  ("@binding:realax.ml:611:4:NADD_MUL:0", {miz|!(x:nadd) (y:nadd).
    (dest_nadd:nadd->num->num)
    ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd)) =
    (\(n:num).
         (dest_nadd:nadd->num->num) (x:nadd)
         ((dest_nadd:nadd->num->num) (y:nadd) (n:num))) [1]
proof
  let x y be nadd;
  !(B:num).
      (!(m:num) (n:num).
           (dist:num#num->num)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
            (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
           (B:num) * ((m:num) + (n:num)))
      ==> (?(B':num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd)
                    ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                    (n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd)
                    ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                   (B':num) * ((m:num) + (n:num))) [2]
  proof
    let B be num;
    assume !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)) [3];
    !(C:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
              (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
             (C:num) * (dist:num#num->num) ((m:num),(n:num)))
        ==> (?(B:num).
                 !(m:num) (n:num).
                     (dist:num#num->num)
                     ((m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                      (n:num) *
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                     (B:num) * ((m:num) + (n:num))) [4]
    proof
      let C be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                 (C:num) * (dist:num#num->num) ((m:num),(n:num)) [5];
      !(D:num).
          (!(m:num) (n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) * (n:num)),
                (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
               (D:num) * (m:num) + (D:num))
          ==> (?(B:num).
                   !(m:num) (n:num).
                       (dist:num#num->num)
                       ((m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd)
                        ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                        (n:num) *
                        (dest_nadd:nadd->num->num) (x:nadd)
                        ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                       (B:num) * ((m:num) + (n:num))) [6]
      proof
        let D be num;
        assume !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) * (n:num)),
                    (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (D:num) * (m:num) + (D:num) [7];
        !(m:num) (n:num).
            (dist:num#num->num)
            ((m:num) *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
            ((D:num) + (C:num) * (B:num)) * ((m:num) + (n:num)) +
            (D:num) +
            (D:num) [8]
        proof
          let m n be num;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (C:num) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) /\
          (C:num) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)) <=
          (C:num) * (B:num) * ((m:num) + (n:num)) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3,5,7;
          ?(n':num).
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd)
               ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd)
               ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
              (n':num) /\
              (n':num) <= (C:num) * (B:num) * ((m:num) + (n:num)) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(C:num) *\n(dist:num#num->num)\n((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num),\n (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))")),3,5,7,9;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (C:num) * (B:num) * ((m:num) + (n:num)) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (D:num) * (n:num) + (D:num) /\
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (C:num) * (B:num) * ((m:num) + (n:num)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,7,11;
          (dist:num#num->num)
          ((n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (D:num) * (n:num) + (D:num) /\
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          (C:num) * (B:num) * ((m:num) + (n:num)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),3,5,7,12;
          (dist:num#num->num)
          ((n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))) +
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,5,7,13;
          ?(n':num).
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (m:num)),
               (n':num)) +
              (dist:num#num->num)
              ((n':num),
               (dest_nadd:nadd->num->num) (x:nadd)
               ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
              ((D:num) * (n:num) + (D:num)) +
              (C:num) * (B:num) * ((m:num) + (n:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(dest_nadd:nadd->num->num) (x:nadd)\n((n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num))")),3,5,7,14;
          (dist:num#num->num)
          ((n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),3,5,7,15;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          (D:num) * (m:num) + (D:num) /\
          (dist:num#num->num)
          ((n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,7,16;
          (dist:num#num->num)
          ((m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) <=
          (D:num) * (m:num) + (D:num) /\
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),3,5,7,17;
          (dist:num#num->num)
          ((m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))) +
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,5,7,18;
          ?(n':num).
              (dist:num#num->num)
              ((m:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (n':num)) +
              (dist:num#num->num)
              ((n':num),
               (n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
              ((D:num) * (m:num) + (D:num)) +
              ((D:num) * (n:num) + (D:num)) +
              (C:num) * (B:num) * ((m:num) + (n:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(dest_nadd:nadd->num->num) (x:nadd)\n((m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num))")),3,5,7,19;
          (dist:num#num->num)
          ((m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),3,5,7,20;
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) =
          ((D:num) + (C:num) * (B:num)) * ((m:num) + (n:num)) +
          (D:num) +
          (D:num) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_ASSOC; ADD_AC]),3,5,7;
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) <=
          ((D:num) + (C:num) * (B:num)) * ((m:num) + (n:num)) +
          (D:num) +
          (D:num) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_LE),3,5,7,22;
          (dist:num#num->num)
          ((m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) /\
          ((D:num) * (m:num) + (D:num)) +
          ((D:num) * (n:num) + (D:num)) +
          (C:num) * (B:num) * ((m:num) + (n:num)) <=
          ((D:num) + (C:num) * (B:num)) * ((m:num) + (n:num)) +
          (D:num) +
          (D:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,5,7,21,23;
          ?(n':num).
              (dist:num#num->num)
              ((m:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
              (n':num) /\
              (n':num) <=
              ((D:num) + (C:num) * (B:num)) * ((m:num) + (n:num)) +
              (D:num) +
              (D:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(D * m + D) + (D * n + D) + C * B * (m + n)")),3,5,7,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,25;
        ?(A:num) (B:num).
            !(m:num) (n:num).
                (dist:num#num->num)
                ((m:num) *
                 (dest_nadd:nadd->num->num) (x:nadd)
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                 (n:num) *
                 (dest_nadd:nadd->num->num) (x:nadd)
                 ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                (A:num) * ((m:num) + (n:num)) + (B:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "D + C * B"; parse_term "D + D"]),3,5,7,8;
        ?(A:num) (B:num).
            (dist:num#num->num)
            (0 *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) 0),
             0 *
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) 0)) =
            0 /\
            (!(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) *
                  (dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                  (n:num) *
                  (dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
                 (A:num) * ((m:num) + (n:num)) + (B:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; DIST_REFL]),3,5,7,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC BOUNDS_NOTZERO),3,5,7,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (X_CHOOSE_TAC (parse_term "D:num")
  (SPEC (parse_term "x:nadd") NADD_MULTIPLICATIVE)),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "C:num") (SPEC (parse_term "x:nadd") NADD_DIST)),3,4;
  ?(B:num).
      !(m:num) (n:num).
          (dist:num#num->num)
          ((m:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (m:num))) <=
          (B:num) * ((m:num) + (n:num)) [28]
    by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "y:nadd") NADD_CAUCHY)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_mul; GSYM nadd_rep; is_nadd]),28;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Properties of multiplication.                                             *)
(* ------------------------------------------------------------------------- *)

let NADD_MUL_SYM = Miz3_inline.prove
 (`!x y. (x ** y) === (y ** x)`,
  ("@binding:realax.ml:641:4:NADD_MUL_SYM:0", {miz|!(x:nadd) (y:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
    ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd)) [1]
proof
  !(y:nadd) (x:nadd).
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd)) [2]
  proof
    let y x be nadd;
    !(A1:num).
        (?(B:num).
             !(n:num).
                 (dist:num#num->num)
                 ((n:num) *
                  (dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                  (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                 (A1:num) * (n:num) + (B:num))
        ==> (?(B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                      (dest_nadd:nadd->num->num) (y:nadd)
                      ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                     (B:num)) [3]
    proof
      let A1 be num;
      !(B1:num).
          (!(n:num).
               (dist:num#num->num)
               ((n:num) *
                (dest_nadd:nadd->num->num) (x:nadd)
                ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
               (A1:num) * (n:num) + (B1:num))
          ==> (?(B:num).
                   !(n:num).
                       (dist:num#num->num)
                       ((dest_nadd:nadd->num->num) (x:nadd)
                        ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                        (dest_nadd:nadd->num->num) (y:nadd)
                        ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                       (B:num)) [4]
      proof
        let B1 be num;
        assume !(n:num).
                   (dist:num#num->num)
                   ((n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd)
                    ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
                   (A1:num) * (n:num) + (B1:num) [5];
        !(A2:num).
            (?(B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((n:num) *
                      (dest_nadd:nadd->num->num) (y:nadd)
                      ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                      (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                     (A2:num) * (n:num) + (B:num))
            ==> (?(B:num).
                     !(n:num).
                         (dist:num#num->num)
                         ((dest_nadd:nadd->num->num) (x:nadd)
                          ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                          (dest_nadd:nadd->num->num) (y:nadd)
                          ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                         (B:num)) [6]
        proof
          let A2 be num;
          !(B2:num).
              (!(n:num).
                   (dist:num#num->num)
                   ((n:num) *
                    (dest_nadd:nadd->num->num) (y:nadd)
                    ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                    (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (A2:num) * (n:num) + (B2:num))
              ==> (?(B:num).
                       !(n:num).
                           (dist:num#num->num)
                           ((dest_nadd:nadd->num->num) (x:nadd)
                            ((dest_nadd:nadd->num->num) (y:nadd)
                            (n:num)),
                            (dest_nadd:nadd->num->num) (y:nadd)
                            ((dest_nadd:nadd->num->num) (x:nadd)
                            (n:num))) <=
                           (B:num)) [7]
          proof
            let B2 be num;
            assume !(n:num).
                       (dist:num#num->num)
                       ((n:num) *
                        (dest_nadd:nadd->num->num) (y:nadd)
                        ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                        (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                       (A2:num) * (n:num) + (B2:num) [8];
            !(n:num).
                (dist:num#num->num)
                ((n:num) *
                 (dest_nadd:nadd->num->num) (x:nadd)
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                 (n:num) *
                 (dest_nadd:nadd->num->num) (y:nadd)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                ((A1:num) + (A2:num)) * (n:num) + (B1:num) + (B2:num) [9]
            proof
              let n be num;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
              (A2:num) * (n:num) + (B2:num) [10]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,8;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
              (A2:num) * (n:num) + (B2:num) [11]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV (funpow 2 RAND_CONV)) [MULT_SYM]),5,8,10;
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num),
               (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
              (A2:num) * (n:num) + (B2:num) [12]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),5,8,11;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num)) <=
              (A1:num) * (n:num) + (B1:num) /\
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num),
               (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
              (A2:num) * (n:num) + (B2:num) [13]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,8,12;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd) (n:num),
               (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
              ((A1:num) * (n:num) + (B1:num)) +
              (A2:num) * (n:num) +
              (B2:num) [14]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_ADD2),5,8,13;
              ?(n':num).
                  (dist:num#num->num)
                  ((n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd)
                   ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                   (n':num)) +
                  (dist:num#num->num)
                  ((n':num),
                   (n:num) *
                   (dest_nadd:nadd->num->num) (y:nadd)
                   ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                  ((A1:num) * (n:num) + (B1:num)) +
                  (A2:num) * (n:num) +
                  (B2:num) [15]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(dest_nadd:nadd->num->num) (x:nadd) (n:num) *\n(dest_nadd:nadd->num->num) (y:nadd) (n:num)")),5,8,14;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
              ((A1:num) * (n:num) + (B1:num)) +
              (A2:num) * (n:num) +
              (B2:num) [16]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (LE_IMP DIST_TRIANGLE)),5,8,15;
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (n:num) *
               (dest_nadd:nadd->num->num) (y:nadd)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
              ((A1:num) * (n:num) + (A2:num) * (n:num)) +
              (B1:num) +
              (B2:num) [17]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC (parse_term "(a + b) + (c + d) = (a + c) + (b + d)")]),5,8,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),5,8,17;
            ?(A:num) (B:num).
                !(n:num).
                    (dist:num#num->num)
                    ((n:num) *
                     (dest_nadd:nadd->num->num) (x:nadd)
                     ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                     (n:num) *
                     (dest_nadd:nadd->num->num) (y:nadd)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                    (A:num) * (n:num) + (B:num) [18]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A1 + A2"; parse_term "B1 + B2"]),5,8,9;
            ?(A:num) (B:num).
                !(n:num).
                    (n:num) *
                    (dist:num#num->num)
                    ((dest_nadd:nadd->num->num) (x:nadd)
                     ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                     (dest_nadd:nadd->num->num) (y:nadd)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
                    (A:num) * (n:num) + (B:num) [19]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIST_LMUL]),5,8,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [BOUNDS_DIVIDED]),5,8,19;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B2:num"))),5,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_THEN (parse_term "A2:num") MP_TAC
  (SPECL [parse_term "y:nadd"; parse_term "x:nadd"] NADD_ALTMUL)),5,6;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B1:num"))),4;
    ?(B:num).
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
             (dest_nadd:nadd->num->num) (y:nadd)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num))) <=
            (B:num) [20] by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_THEN (parse_term "A1:num") MP_TAC
  (SPECL [parse_term "x:nadd"; parse_term "y:nadd"] NADD_ALTMUL)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_MUL]),20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. (x ** (y ** z)) === ((x ** y) ** z)`,
  ("@binding:realax.ml:658:4:NADD_MUL_ASSOC:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd) (x:nadd)
    ((nadd_mul:nadd->nadd->nadd) (y:nadd) (z:nadd)))
    ((nadd_mul:nadd->nadd->nadd)
     ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
    (z:nadd)) [1]
proof
  let x y z be nadd;
  (nadd_eq:nadd->nadd->bool)
  ((mk_nadd:(num->num)->nadd)
  (\(n:num).
       (dest_nadd:nadd->num->num) (x:nadd)
       ((dest_nadd:nadd->num->num)
        ((nadd_mul:nadd->nadd->nadd) (y:nadd) (z:nadd))
       (n:num))))
  ((mk_nadd:(num->num)->nadd)
  (\(n:num).
       (dest_nadd:nadd->num->num)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
       ((dest_nadd:nadd->num->num) (z:nadd) (n:num)))) [2]
    by REWRITE_TAC [NADD_MUL; NADD_EQ_REFL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [nadd_mul]),2;
|miz}));;

let NADD_MUL_LID = Miz3_inline.prove
 (`!x. (&1 ** x) === x`,
  ("@binding:realax.ml:663:4:NADD_MUL_LID:0", {miz|!(x:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1) (x:nadd))
    (x:nadd) [1]
proof
  !(x:nadd).
      (nadd_eq:nadd->nadd->bool)
      ((mk_nadd:(num->num)->nadd)
      (\(n:num). (dest_nadd:nadd->num->num) (x:nadd) (n:num)))
      (x:nadd) [2] by REWRITE_TAC [nadd_abs; NADD_EQ_REFL; ETA_AX];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NADD_OF_NUM; nadd_mul; MULT_CLAUSES]),2;
|miz}));;

let NADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. x ** (y ++ z) === (x ** y) ++ (x ** z)`,
  ("@binding:realax.ml:668:4:NADD_LDISTRIB:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd) (x:nadd)
    ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)))
    ((nadd_add:nadd->nadd->nadd)
     ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
    ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))) [1]
proof
  !(y:nadd) (x:nadd) (z:nadd).
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)))
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))) [2]
  proof
    let y x z be nadd;
    !(B:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) ((m:num) + (n:num)),
              (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
              (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
             (B:num))
        ==> (?(B':num).
                 !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                       (dest_nadd:nadd->num->num) (z:nadd) (n:num)),
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (z:nadd) (n:num))) <=
                     (B':num)) [3]
    proof
      let B be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd)
                  ((m:num) + (n:num)),
                  (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                 (B:num) [4];
      !(n:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
            (dest_nadd:nadd->num->num) (z:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (z:nadd) (n:num))) <=
          (B:num) [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),4,5;
    ?(B:num).
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (dest_nadd:nadd->num->num) (z:nadd) (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)) +
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (z:nadd) (n:num))) <=
            (B:num) [6]
      by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_ADDITIVE)),3;
    ?(B:num).
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_mul:nadd->nadd->nadd) (x:nadd)
             ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)))
             (n:num),
             (dest_nadd:nadd->num->num)
             ((nadd_add:nadd->nadd->nadd)
              ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
             ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)))
             (n:num)) <=
            (B:num) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NADD_ADD; NADD_MUL]),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_MUL_WELLDEF_LEMMA = Miz3_inline.prove
 (`!x y y'. y === y' ==> (x ** y) === (x ** y')`,
  ("@binding:realax.ml:675:4:NADD_MUL_WELLDEF_LEMMA:0", {miz|!(x:nadd) (y:nadd) (y':nadd).
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
    ==> (nadd_eq:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y':nadd)) [1]
proof
  !(y:nadd) (x:nadd) (y':nadd).
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
      ==> (nadd_eq:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y':nadd)) [2]
  proof
    let y x y' be nadd;
    !(B1:num).
        (!(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
             (B1:num))
        ==> (?(B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                      (dest_nadd:nadd->num->num) (x:nadd)
                      ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
                     (B:num)) [3]
    proof
      let B1 be num;
      assume !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
                  (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
                 (B1:num) [4];
      !(B2:num).
          (!(m:num) (n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
               (B2:num) * (dist:num#num->num) ((m:num),(n:num)))
          ==> (?(B:num).
                   !(n:num).
                       (dist:num#num->num)
                       ((dest_nadd:nadd->num->num) (x:nadd)
                        ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                        (dest_nadd:nadd->num->num) (x:nadd)
                        ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
                       (B:num)) [5]
      proof
        let B2 be num;
        assume !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd) (m:num),
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B2:num) * (dist:num#num->num) ((m:num),(n:num)) [6];
        !(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
             (dest_nadd:nadd->num->num) (x:nadd)
             ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
            (B2:num) * (B1:num) [7]
        proof
          let n be num;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
           (dest_nadd:nadd->num->num) (x:nadd)
           ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
          (B2:num) *
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (dest_nadd:nadd->num->num) (y':nadd) (n:num)) /\
          (B2:num) *
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
           (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
          (B2:num) * (B1:num) [8]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),4,6;
          ?(n':num).
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
               (dest_nadd:nadd->num->num) (x:nadd)
               ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
              (n':num) /\
              (n':num) <= (B2:num) * (B1:num) [9]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(B2:num) *\n(dist:num#num->num)\n((dest_nadd:nadd->num->num) (y:nadd) (n:num),\n (dest_nadd:nadd->num->num) (y':nadd) (n:num))")),4,6,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B2 * B1")),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "B2:num") (SPEC (parse_term "x:nadd") NADD_DIST)),4,5;
    (?(B:num).
         !(n:num).
             (dist:num#num->num)
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num),
              (dest_nadd:nadd->num->num) (y':nadd) (n:num)) <=
             (B:num))
    ==> (?(B:num).
             !(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y:nadd) (n:num)),
                  (dest_nadd:nadd->num->num) (x:nadd)
                  ((dest_nadd:nadd->num->num) (y':nadd) (n:num))) <=
                 (B:num)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B1:num"))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_MUL]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_MUL_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y'
               ==> (x ** y) === (x' ** y')`,
  ("@binding:realax.ml:685:4:NADD_MUL_WELLDEF:0", {miz|!(x:nadd) (x':nadd) (y:nadd) (y':nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
    ==> (nadd_eq:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
        ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [1]
proof
  !(x:nadd) (y:nadd) (x':nadd) (y':nadd).
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) /\
      (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
      ==> (nadd_eq:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [2]
  proof
    let x y x' y' be nadd;
    (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd)
    ==> (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd)
    ==> (nadd_eq:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
        ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [3]
    proof
      assume (nadd_eq:nadd->nadd->bool) (y:nadd) (y':nadd) [4];
      assume (nadd_eq:nadd->nadd->bool) (x:nadd) (x':nadd) [5];
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)) [6]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_MUL_WELLDEF_LEMMA),5,4,5;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd)) /\
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NADD_MUL_SYM]),5,4,6;
      ?(y':nadd).
          (nadd_eq:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          (y':nadd) /\
          (nadd_eq:nadd->nadd->bool) (y':nadd)
          ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(nadd_mul:nadd->nadd->nadd) (y:nadd) (x:nadd)")),5,4,7;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),5,4,8;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)) /\
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd))
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NADD_MUL_SYM]),5,4,9;
      ?(y':nadd).
          (nadd_eq:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          (y':nadd) /\
          (nadd_eq:nadd->nadd->bool) (y':nadd)
          ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(nadd_mul:nadd->nadd->nadd) (y:nadd) (x':nadd)")),5,4,10;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),5,4,11;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_MUL_WELLDEF_LEMMA),5,4,4;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd)) /\
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,12,13;
      ?(y'':nadd).
          (nadd_eq:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          (y'':nadd) /\
          (nadd_eq:nadd->nadd->bool) (y'':nadd)
          ((nadd_mul:nadd->nadd->nadd) (x':nadd) (y':nadd)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(nadd_mul:nadd->nadd->nadd) (x':nadd) (y:nadd)")),5,4,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),5,4,15;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_OF_NUM_MUL = Miz3_inline.prove
 (`!m n. &m ** &n === &(m * n)`,
  ("@binding:realax.ml:695:4:NADD_OF_NUM_MUL:0", {miz|!(m:num) (n:num).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (m:num))
    ((nadd_of_num:num->nadd) (n:num)))
    ((nadd_of_num:num->nadd) ((m:num) * (n:num))) [1]
proof
  !(m:num) (n:num).
      ?(B:num).
          !(n':num).
              (dist:num#num->num)
              ((m:num) * (n:num) * (n':num),
               ((m:num) * (n:num)) * (n':num)) <=
              (B:num) [2] by REWRITE_TAC [MULT_ASSOC; DIST_REFL; LE_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; NADD_OF_NUM; NADD_MUL]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few handy lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let NADD_LE_0 = Miz3_inline.prove
 (`!x. &0 <<= x`,
  ("@binding:realax.ml:704:4:NADD_LE_0:0", {miz|!(x:nadd).
    (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) 0) (x:nadd) [1]
proof
  let x be nadd;
qed by REWRITE_TAC [nadd_le; NADD_OF_NUM; MULT_CLAUSES; LE_0];
|miz}));;

let NADD_EQ_IMP_LE = Miz3_inline.prove
 (`!x y. x === y ==> x <<= y`,
  ("@binding:realax.ml:709:4:NADD_EQ_IMP_LE:0", {miz|!(x:nadd) (y:nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [1]
proof
  let x y be nadd;
  !(B:num).
      (!(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))
      ==> (?(B':num).
               !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B':num)) [2]
  proof
    let B be num;
    assume !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num) [3];
    !(n:num).
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
        (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "B:num")),3,4;
  (?(B:num).
       !(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) /\
           (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (B:num))
  ==> (?(B:num).
           !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:num"))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; nadd_le; DIST_LE_CASES]),5;
|miz}));;

let NADD_LE_LMUL = Miz3_inline.prove
 (`!x y z. y <<= z ==> (x ** y) <<= (x ** z)`,
  ("@binding:realax.ml:716:4:NADD_LE_LMUL:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_le:nadd->nadd->bool) (y:nadd) (z:nadd)
    ==> (nadd_le:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [1]
proof
  !(y:nadd) (x:nadd) (z:nadd).
      (nadd_le:nadd->nadd->bool) (y:nadd) (z:nadd)
      ==> (nadd_le:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [2]
  proof
    let y x z be nadd;
    !(d:nadd).
        (nadd_eq:nadd->nadd->bool) (z:nadd)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
        ==> (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
            ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [3]
    proof
      let d be nadd;
      assume (nadd_eq:nadd->nadd->bool) (z:nadd)
             ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)) [4];
      (nadd_eq:nadd->nadd->bool) (x:nadd) (x:nadd) /\
      (nadd_eq:nadd->nadd->bool) (z:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NADD_EQ_REFL]),4;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NADD_MUL_WELLDEF),4,5;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)))
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd))) /\
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NADD_LDISTRIB]),4,6;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd)))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))) /\
      (nadd_eq:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd)
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [NADD_EQ_SYM]),4,7;
      ?(y':nadd).
          (nadd_eq:nadd->nadd->bool)
          ((nadd_add:nadd->nadd->nadd)
           ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd)))
          (y':nadd) /\
          (nadd_eq:nadd->nadd->bool) (y':nadd)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) (x:nadd)\n((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))")),4,8;
      (nadd_eq:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd)))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),4,9;
      (nadd_le:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd)))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,10;
      (nadd_le:nadd->nadd->bool)
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd))) /\
      (nadd_le:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd)))
      ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NADD_LE_ADD]),4,11;
      ?(y':nadd).
          (nadd_le:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))
          (y':nadd) /\
          (nadd_le:nadd->nadd->bool) (y':nadd)
          ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_add:nadd->nadd->nadd) ((nadd_mul:nadd->nadd->nadd) (x:nadd) (y:nadd))\n((nadd_mul:nadd->nadd->nadd) (x:nadd) (d:nadd))")),4,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,13;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "d:nadd")) (MATCH_MP NADD_LE_EXISTS))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_LE_RMUL = Miz3_inline.prove
 (`!x y z. x <<= y ==> (x ** z) <<= (y ** z)`,
  ("@binding:realax.ml:730:4:NADD_LE_RMUL:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_le:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))
        ((nadd_mul:nadd->nadd->nadd) (y:nadd) (z:nadd)) [1] by MESON_TAC [NADD_LE_LMUL; NADD_LE_WELLDEF; NADD_MUL_SYM];
|miz}));;

let NADD_LE_RADD = Miz3_inline.prove
 (`!x y z. x ++ z <<= y ++ z <=> x <<= y`,
  ("@binding:realax.ml:734:4:NADD_LE_RADD:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_le:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (z:nadd))
    ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)) =
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [1]
proof
  !(z:nadd) (x:nadd) (y:nadd).
      (nadd_le:nadd->nadd->bool)
      ((nadd_add:nadd->nadd->nadd) (x:nadd) (z:nadd))
      ((nadd_add:nadd->nadd->nadd) (y:nadd) (z:nadd)) =
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [2]
  proof
    let z x y be nadd;
    (?(B:num).
     !(n:num).
         (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
         (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) =
    (?(B:num).
     !(n:num).
         (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
         (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) [3]
      by REFL_TAC;
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (B:num) + (dest_nadd:nadd->num->num) (y:nadd) (n:num)) =
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) [4] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) RAND_CONV)
  [ADD_SYM]),3;
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (dest_nadd:nadd->num->num) (z:nadd) (n:num) <=
             (B:num) +
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
             (dest_nadd:nadd->num->num) (z:nadd) (n:num)) =
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL]),4;
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (dest_nadd:nadd->num->num) (z:nadd) (n:num) <=
             ((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (dest_nadd:nadd->num->num) (z:nadd) (n:num)) +
             (B:num)) =
    (?(B:num).
         !(n:num).
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
             (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) [6] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) RAND_CONV)
  [ADD_SYM]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; NADD_ADD]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_LE_LADD = Miz3_inline.prove
 (`!x y z. x ++ y <<= x ++ z <=> y <<= z`,
  ("@binding:realax.ml:743:4:NADD_LE_LADD:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_le:nadd->nadd->bool)
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
    ((nadd_add:nadd->nadd->nadd) (x:nadd) (z:nadd)) =
    (nadd_le:nadd->nadd->bool) (y:nadd) (z:nadd) [1] by MESON_TAC [NADD_LE_RADD; NADD_ADD_SYM; NADD_LE_WELLDEF];
|miz}));;

let NADD_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x ++ y) ** z === x ** z ++ y ** z`,
  ("@binding:realax.ml:747:4:NADD_RDISTRIB:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (nadd_eq:nadd->nadd->bool)
    ((nadd_mul:nadd->nadd->nadd)
     ((nadd_add:nadd->nadd->nadd) (x:nadd) (y:nadd))
    (z:nadd))
    ((nadd_add:nadd->nadd->nadd)
     ((nadd_mul:nadd->nadd->nadd) (x:nadd) (z:nadd))
    ((nadd_mul:nadd->nadd->nadd) (y:nadd) (z:nadd))) [1] by MESON_TAC
  [NADD_LDISTRIB;
  NADD_MUL_SYM;
  NADD_ADD_WELLDEF;
  NADD_EQ_TRANS;
  NADD_EQ_REFL;
  NADD_EQ_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Archimedean property in a more useful form.                           *)
(* ------------------------------------------------------------------------- *)

let NADD_ARCH_MULT = Miz3_inline.prove
 (`!x k. ~(x === &0) ==> ?N. &k <<= &N ** x`,
  ("@binding:realax.ml:756:4:NADD_ARCH_MULT:0", {miz|!(x:nadd) (k:num).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(N:num).
             (nadd_le:nadd->nadd->bool)
             ((nadd_of_num:num->nadd) (k:num))
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (N:num))
             (x:nadd))) [1]
proof
  !(k:num) (x:nadd).
      ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
      ==> (?(N:num).
               (nadd_le:nadd->nadd->bool)
               ((nadd_of_num:num->nadd) (k:num))
               ((nadd_mul:nadd->nadd->nadd)
                ((nadd_of_num:num->nadd) (N:num))
               (x:nadd))) [2]
  proof
    let k be num;
    let x be nadd;
    !(B:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
             (B:num) * ((m:num) + (n:num)))
        ==> (!(B':num).
                 ~(!(n:num).
                       (dist:num#num->num)
                       ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                        (dest_nadd:nadd->num->num)
                        ((nadd_of_num:num->nadd) 0)
                        (n:num)) <=
                       (B':num)))
        ==> (?(N:num) (B':num).
                 !(n:num).
                     (dest_nadd:nadd->num->num)
                     ((nadd_of_num:num->nadd) (k:num))
                     (n:num) <=
                     (dest_nadd:nadd->num->num)
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (N:num))
                     (x:nadd))
                     (n:num) +
                     (B':num)) [3]
    proof
      let B be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                 (B:num) * ((m:num) + (n:num)) [4];
      !(N:num).
          (B:num) + (k:num) <
          (dest_nadd:nadd->num->num) (x:nadd) (N:num)
          ==> (?(N':num) (B':num).
                   !(n:num).
                       (k:num) * (n:num) <=
                       (dest_nadd:nadd->num->num)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (N':num))
                       (x:nadd))
                       (n:num) +
                       (B':num)) [5]
      proof
        let N be num;
        assume (B:num) + (k:num) <
               (dest_nadd:nadd->num->num) (x:nadd) (N:num) [6];
        !(i:num).
            (k:num) * (i:num) <=
            (dest_nadd:nadd->num->num)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))
            (i:num) +
            (B:num) * (N:num) [7]
        proof
          let i be num;
          (B:num) + (k:num) <
          (dest_nadd:nadd->num->num) (x:nadd) (N:num)
          ==> (!(m:num) (n:num).
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                   (B:num) * ((m:num) + (n:num)) /\
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B:num) * ((m:num) + (n:num)))
          ==> (k:num) * (i:num) + (B:num) * (i:num) <=
              (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) /\
              (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) <=
              (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
              (B:num) * ((N:num) + (i:num)) [8]
          proof
            assume (B:num) + (k:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (N:num) [9];
            assume !(m:num) (n:num).
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                       (B:num) * ((m:num) + (n:num)) /\
                       (n:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                       (B:num) * ((m:num) + (n:num)) [10];
            (k:num) + (B:num) <
            (dest_nadd:nadd->num->num) (x:nadd) (N:num) [11]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),10,9,9;
            (k:num) + (B:num) <=
            (dest_nadd:nadd->num->num) (x:nadd) (N:num) [12]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LT_IMP_LE),10,9,11;
            (k:num) + (B:num) <=
            (dest_nadd:nadd->num->num) (x:nadd) (N:num) \/
            (i:num) = 0 [13]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ1_TAC),10,9,12;
            ((k:num) + (B:num)) * (i:num) <=
            (dest_nadd:nadd->num->num) (x:nadd) (N:num) * (i:num) [14]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),10,9,13;
            ((k:num) + (B:num)) * (i:num) <=
            (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) [15]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),10,9,14;
            (k:num) * (i:num) + (B:num) * (i:num) <=
            (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB]),10,9,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,9,16;
          (k:num) * (i:num) + (B:num) * (i:num) <=
          (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) /\
          (i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num) <=
          (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
          (B:num) * ((N:num) + (i:num)) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES])),4,6,8;
          ?(n:num).
              (k:num) * (i:num) + (B:num) * (i:num) <= (n:num) /\
              (n:num) <=
              (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
              (B:num) * ((N:num) + (i:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "(i:num) * (dest_nadd:nadd->num->num) (x:nadd) (N:num)")),4,6,17;
          (k:num) * (i:num) + (B:num) * (i:num) <=
          (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
          (B:num) * ((N:num) + (i:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,6,18;
          (k:num) * (i:num) + (B:num) * (i:num) <=
          ((N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
           (B:num) * (N:num)) +
          (B:num) * (i:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB]),4,6,19;
          ?(p:num).
              (k:num) * (i:num) + (p:num) <=
              ((N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
               (B:num) * (N:num)) +
              (p:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "B * i")),4,6,20;
          (k:num) * (i:num) <=
          (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (i:num) +
          (B:num) * (N:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_ADD_RCANCEL))))),4,6,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NADD_MUL; NADD_OF_NUM]),4,6,22;
        !(n:num).
            (k:num) * (n:num) <=
            (dest_nadd:nadd->num->num)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))
            (n:num) +
            (B:num) * (N:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "i:num")),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "N:num"; parse_term "B * N"]),4,6,23;
      (?(n:num).
           (B:num) + (k:num) <
           (dest_nadd:nadd->num->num) (x:nadd) (n:num))
      ==> (?(N:num) (B':num).
               !(n:num).
                   (k:num) * (n:num) <=
                   (dest_nadd:nadd->num->num)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (N:num))
                   (x:nadd))
                   (n:num) +
                   (B':num)) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),4,5;
      (?(n:num).
           ~((dist:num#num->num)
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num),0 * (n:num)) <=
             (B:num) + (k:num)))
      ==> (?(N:num) (B':num).
               !(n:num).
                   (k:num) * (n:num) <=
                   (dest_nadd:nadd->num->num)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (N:num))
                   (x:nadd))
                   (n:num) +
                   (B':num)) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_CLAUSES; DIST_RZERO; NOT_LE]),4,24;
      ~(!(n:num).
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (dest_nadd:nadd->num->num) ((nadd_of_num:num->nadd) 0)
             (n:num)) <=
            (B:num) + (k:num))
      ==> (?(N:num) (B':num).
               !(n:num).
                   (dest_nadd:nadd->num->num)
                   ((nadd_of_num:num->nadd) (k:num))
                   (n:num) <=
                   (dest_nadd:nadd->num->num)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (N:num))
                   (x:nadd))
                   (n:num) +
                   (B':num)) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM; NADD_OF_NUM]),4,25;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "B + k")))),4,26;
    (!(B:num).
         ~(!(n:num).
               (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (dest_nadd:nadd->num->num) ((nadd_of_num:num->nadd) 0)
                (n:num)) <=
               (B:num)))
    ==> (?(N:num) (B:num).
             !(n:num).
                 (dest_nadd:nadd->num->num)
                 ((nadd_of_num:num->nadd) (k:num))
                 (n:num) <=
                 (dest_nadd:nadd->num->num)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (N:num))
                 (x:nadd))
                 (n:num) +
                 (B:num)) [27]
      by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_TAC (parse_term "B:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_eq; nadd_le; NOT_EXISTS_THM]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_ARCH_ZERO = Miz3_inline.prove
 (`!x k. (!n. &n ** x <<= k) ==> (x === &0)`,
  ("@binding:realax.ml:777:4:NADD_ARCH_ZERO:0", {miz|!(x:nadd) (k:nadd).
    (!(n:num).
         (nadd_le:nadd->nadd->bool)
         ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))
         (x:nadd))
         (k:nadd))
    ==> (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0) [1]
proof
  !(k:nadd) (x:nadd).
      (!(n:num).
           (nadd_le:nadd->nadd->bool)
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) (n:num))
           (x:nadd))
           (k:nadd))
      ==> (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2]
  proof
    let k x be nadd;
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> ~(!(n:num).
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd))
              (k:nadd)) [3]
    proof
      assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
              ((nadd_of_num:num->nadd) 0) [4];
      !(p:num).
          (nadd_le:nadd->nadd->bool) (k:nadd)
          ((nadd_of_num:num->nadd) (p:num))
          ==> (?(n:num).
                   ~(nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    (k:nadd)) [5]
      proof
        let p be num;
        assume (nadd_le:nadd->nadd->bool) (k:nadd)
               ((nadd_of_num:num->nadd) (p:num)) [6];
        !(N:num).
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) (p:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))
            ==> (?(n:num).
                     ~(nadd_le:nadd->nadd->bool)
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (x:nadd))
                      (k:nadd)) [7]
        proof
          let N be num;
          assume (nadd_le:nadd->nadd->bool)
                 ((nadd_of_num:num->nadd) (p:num))
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (N:num))
                 (x:nadd)) [8];
          (nadd_le:nadd->nadd->bool)
          ((nadd_mul:nadd->nadd->nadd)
           ((nadd_of_num:num->nadd) ((N:num) + 1))
          (x:nadd))
          (k:nadd)
          ==> (F:bool) [9]
          proof
            assume (nadd_le:nadd->nadd->bool)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) ((N:num) + 1))
                   (x:nadd))
                   (k:nadd) [10];
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (1 + (N:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             ((nadd_of_num:num->nadd) (N:num)))
            (x:nadd)) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NADD_OF_NUM_ADD; NADD_MUL_WELLDEF; NADD_EQ_REFL; NADD_EQ_SYM]),6,8,10;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             ((nadd_of_num:num->nadd) (N:num)))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NADD_RDISTRIB; NADD_MUL_SYM; NADD_EQ_SYM; NADD_EQ_TRANS]),6,8,10;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (1 + (N:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             ((nadd_of_num:num->nadd) (N:num)))
            (x:nadd)) /\
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             ((nadd_of_num:num->nadd) (N:num)))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,10,11,12;
            ?(y:nadd).
                (nadd_eq:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (1 + (N:num)))
                (x:nadd))
                (y:nadd) /\
                (nadd_eq:nadd->nadd->bool) (y:nadd)
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) 1)
                 (x:nadd))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (N:num))
                (x:nadd))) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd)\n((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)\n((nadd_of_num:num->nadd) (N:num)))\n(x:nadd)")),6,8,10,13;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (1 + (N:num)))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),6,8,10,14;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [NADD_ADD_WELLDEF; NADD_EQ_REFL; NADD_MUL_LID]),6,8,10;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (1 + (N:num)))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) /\
            (nadd_eq:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1)
             (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,10,15,16;
            ?(y:nadd).
                (nadd_eq:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (1 + (N:num)))
                (x:nadd))
                (y:nadd) /\
                (nadd_eq:nadd->nadd->bool) (y:nadd)
                ((nadd_add:nadd->nadd->nadd) (x:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (N:num))
                (x:nadd))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_add:nadd->nadd->nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 1) (x:nadd))\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num)) (x:nadd))")),6,8,10,17;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (1 + (N:num)))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),6,8,10,18;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) ((N:num) + 1))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6,8,10,19;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) ((N:num) + 1))
            (x:nadd))
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            ==> (nadd_le:nadd->nadd->bool)
                ((nadd_add:nadd->nadd->nadd) (x:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (N:num))
                (x:nadd)))
                (k:nadd) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NADD_LE_WELLDEF; NADD_EQ_REFL]),6,8,10;
            (nadd_le:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            (k:nadd) [22] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(nadd_eq:nadd->nadd->bool)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) ((N:num) + 1))\n(x:nadd))\n((nadd_add:nadd->nadd->nadd) (x:nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num)) (x:nadd)))")
  MP_TAC),6,8,10,20,21;
            (nadd_le:nadd->nadd->bool) (k:nadd)
            ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 0)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NADD_LE_TRANS; NADD_LE_WELLDEF; NADD_EQ_REFL; NADD_ADD_LID]),6,8,10;
            (nadd_le:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            (k:nadd) /\
            (nadd_le:nadd->nadd->bool) (k:nadd)
            ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 0)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,8,10,22,23;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_add:nadd->nadd->nadd) (x:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (N:num))
                (x:nadd)))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) 0)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (N:num))
                (x:nadd))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "k:nadd")),6,8,10,24;
            (nadd_le:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd) (x:nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd)))
            ((nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) 0)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (N:num))
            (x:nadd))) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),6,8,10,25;
            ?(z:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_add:nadd->nadd->nadd) (x:nadd) (z:nadd))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) 0)
                (z:nadd)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num)) (x:nadd)")),6,8,10,26;
            (nadd_le:nadd->nadd->bool) (x:nadd)
            ((nadd_of_num:num->nadd) 0) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL NADD_LE_RADD))))),6,8,10,27;
            ~(nadd_eq:nadd->nadd->bool) (x:nadd)
             ((nadd_of_num:num->nadd) 0)
            ==> (F:bool) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NADD_LE_ANTISYM; NADD_LE_0]),6,8,10,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)")),4,6,8,10,29;
          ~(nadd_le:nadd->nadd->bool)
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) ((N:num) + 1))
           (x:nadd))
           (k:nadd) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,8,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),4,6,8,30;
        (!(k':num).
             ?(N:num).
                 (nadd_le:nadd->nadd->bool)
                 ((nadd_of_num:num->nadd) (k':num))
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (N:num))
                 (x:nadd)))
        ==> (?(n:num).
                 ~(nadd_le:nadd->nadd->bool)
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd))
                  (k:nadd)) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "N:num")) (SPEC (parse_term "p:num")))),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_ARCH_MULT))),4,6,31;
      ?(n:num).
          ~(nadd_le:nadd->nadd->bool)
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) (n:num))
           (x:nadd))
           (k:nadd) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "p:num") (SPEC (parse_term "k:nadd") NADD_ARCH)),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM]),4,32;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NADD_ARCH_LEMMA = Miz3_inline.prove
 (`!x y z. (!n. &n ** x <<= &n ** y ++ z) ==> x <<= y`,
  ("@binding:realax.ml:803:4:NADD_ARCH_LEMMA:0", {miz|!(x:nadd) (y:nadd) (z:nadd).
    (!(n:num).
         (nadd_le:nadd->nadd->bool)
         ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))
         (x:nadd))
         ((nadd_add:nadd->nadd->nadd)
          ((nadd_mul:nadd->nadd->nadd)
           ((nadd_of_num:num->nadd) (n:num))
          (y:nadd))
         (z:nadd)))
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [1]
proof
  !(z:nadd) (x:nadd) (y:nadd).
      (!(n:num).
           (nadd_le:nadd->nadd->bool)
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) (n:num))
           (x:nadd))
           ((nadd_add:nadd->nadd->nadd)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (y:nadd))
           (z:nadd)))
      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [2]
  proof
    let z x y be nadd;
    assume !(n:num).
               (nadd_le:nadd->nadd->bool)
               ((nadd_mul:nadd->nadd->nadd)
                ((nadd_of_num:num->nadd) (n:num))
               (x:nadd))
               ((nadd_add:nadd->nadd->nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (y:nadd))
               (z:nadd)) [3];
    (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [4]
    proof
      assume (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,5;
    (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd)
    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [6]
    proof
      assume (nadd_le:nadd->nadd->bool) (y:nadd) (x:nadd) [7];
      !(d:nadd).
          (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
          ==> (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [8]
      proof
        let d be nadd;
        assume (nadd_eq:nadd->nadd->bool) (x:nadd)
               ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)) [9];
        !(n:num).
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (d:nadd))
            (z:nadd) [10] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [NADD_MUL_WELLDEF;
  NADD_LE_WELLDEF;
  NADD_LDISTRIB;
  NADD_LE_LADD;
  NADD_EQ_REFL]),3,7,9;
        ?(k:nadd).
            !(n:num).
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (d:nadd))
                (k:nadd) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "z:nadd")),3,7,9,10;
        (nadd_eq:nadd->nadd->bool) (d:nadd) ((nadd_of_num:num->nadd) 0) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_ARCH_ZERO),3,7,9,11;
        (nadd_eq:nadd->nadd->bool) (y:nadd) (y:nadd) /\
        (nadd_eq:nadd->nadd->bool) (d:nadd) ((nadd_of_num:num->nadd) 0) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NADD_EQ_REFL]),3,7,9,12;
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
        ((nadd_add:nadd->nadd->nadd) (y:nadd)
        ((nadd_of_num:num->nadd) 0)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_ADD_WELLDEF),3,7,9,13;
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd)
        ((nadd_of_num:num->nadd) 0))
        (y:nadd) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NADD_ADD_LID; NADD_ADD_WELLDEF; NADD_EQ_TRANS; NADD_ADD_SYM]),3,7,9;
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
        ((nadd_add:nadd->nadd->nadd) (y:nadd)
        ((nadd_of_num:num->nadd) 0)) /\
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd)
        ((nadd_of_num:num->nadd) 0))
        (y:nadd) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,7,9,14,15;
        ?(y':nadd).
            (nadd_eq:nadd->nadd->bool)
            ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
            (y':nadd) /\
            (nadd_eq:nadd->nadd->bool) (y':nadd) (y:nadd) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_add:nadd->nadd->nadd) (y:nadd) ((nadd_of_num:num->nadd) 0)")),3,7,9,16;
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
        (y:nadd) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),3,7,9,17;
        (nadd_eq:nadd->nadd->bool) (x:nadd)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)) /\
        (nadd_eq:nadd->nadd->bool)
        ((nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd))
        (y:nadd) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,18;
        ?(y':nadd).
            (nadd_eq:nadd->nadd->bool) (x:nadd) (y':nadd) /\
            (nadd_eq:nadd->nadd->bool) (y':nadd) (y:nadd) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(nadd_add:nadd->nadd->nadd) (y:nadd) (d:nadd)")),3,7,9,19;
        (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),3,7,9,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),3,7,9,21;
      (nadd_le:nadd->nadd->bool) (x:nadd) (y:nadd) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "d:nadd")) (MATCH_MP NADD_LE_EXISTS))),3,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,7,22;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC
  (SPECL [parse_term "x:nadd"; parse_term "y:nadd"] NADD_LE_TOTAL)),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

let NADD_COMPLETE = Miz3_inline.prove
 (`!P. (?x. P x) /\ (?M. !x. P x ==> x <<= M) ==>
       ?M. (!x. P x ==> x <<= M) /\
           !M'. (!x. P x ==> x <<= M') ==> M <<= M'`,
  ("@binding:realax.ml:824:4:NADD_COMPLETE:0", {miz|!(P:nadd->bool).
    (?(x:nadd). (P:nadd->bool) (x:nadd)) /\
    (?(M:nadd).
         !(x:nadd).
             (P:nadd->bool) (x:nadd)
             ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd))
    ==> (?(M:nadd).
             (!(x:nadd).
                  (P:nadd->bool) (x:nadd)
                  ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
             (!(M':nadd).
                  (!(x:nadd).
                       (P:nadd->bool) (x:nadd)
                       ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                           (M':nadd))
                  ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [1]
proof
  let P be nadd->bool;
  !(m:nadd) (a:nadd).
      (!(x:nadd).
           (P:nadd->bool) (x:nadd)
           ==> (nadd_le:nadd->nadd->bool) (x:nadd) (m:nadd))
      ==> (P:nadd->bool) (a:nadd)
      ==> (?(M:nadd).
               (!(x:nadd).
                    (P:nadd->bool) (x:nadd)
                    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
               (!(M':nadd).
                    (!(x:nadd).
                         (P:nadd->bool) (x:nadd)
                         ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                             (M':nadd))
                    ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [2]
  proof
    let m a be nadd;
    assume !(x:nadd).
               (P:nadd->bool) (x:nadd)
               ==> (nadd_le:nadd->nadd->bool) (x:nadd) (m:nadd) [3];
    assume (P:nadd->bool) (a:nadd) [4];
    !(n:num).
        ?(r:num).
            (?(x:nadd).
                 (P:nadd->bool) (x:nadd) /\
                 (nadd_le:nadd->nadd->bool)
                 ((nadd_of_num:num->nadd) (r:num))
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 (x:nadd))) /\
            (!(r':num).
                 (?(x:nadd).
                      (P:nadd->bool) (x:nadd) /\
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_of_num:num->nadd) (r':num))
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (x:nadd)))
                 ==> (r':num) <= (r:num)) [5]
    proof
      let n be num;
      (P:nadd->bool) (a:nadd) /\
      (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) 0)
      ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))
      (a:nadd)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NADD_LE_0]),4,3;
      ?(r':num) (x:nadd).
          (P:nadd->bool) (x:nadd) /\
          (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) (r':num))
          ((nadd_mul:nadd->nadd->nadd)
           ((nadd_of_num:num->nadd) (n:num))
          (x:nadd)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "a:nadd"]),4,3,6;
      !(N:num).
          (nadd_le:nadd->nadd->bool) (m:nadd)
          ((nadd_of_num:num->nadd) (N:num))
          ==> (?(M:num).
                   !(r':num).
                       (?(x:nadd).
                            (P:nadd->bool) (x:nadd) /\
                            (nadd_le:nadd->nadd->bool)
                            ((nadd_of_num:num->nadd) (r':num))
                            ((nadd_mul:nadd->nadd->nadd)
                             ((nadd_of_num:num->nadd) (n:num))
                            (x:nadd)))
                       ==> (r':num) <= (M:num)) [8]
      proof
        let N be num;
        assume (nadd_le:nadd->nadd->bool) (m:nadd)
               ((nadd_of_num:num->nadd) (N:num)) [9];
        !(p:num).
            (?(x:nadd).
                 (P:nadd->bool) (x:nadd) /\
                 (nadd_le:nadd->nadd->bool)
                 ((nadd_of_num:num->nadd) (p:num))
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 (x:nadd)))
            ==> (p:num) <= (n:num) * (N:num) [10]
        proof
          let p be num;
          !(w:nadd).
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd) (p:num))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (w:nadd))
              ==> (P:nadd->bool) (w:nadd)
              ==> (p:num) <= (n:num) * (N:num) [11]
          proof
            let w be nadd;
            assume (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) (p:num))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (w:nadd)) [12];
            assume (P:nadd->bool) (w:nadd) [13];
            (nadd_le:nadd->nadd->bool) (w:nadd) (m:nadd) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,9,13,12,13;
            (nadd_le:nadd->nadd->bool) (w:nadd) (m:nadd) /\
            (nadd_le:nadd->nadd->bool) (m:nadd)
            ((nadd_of_num:num->nadd) (N:num)) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,13,12,14;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool) (w:nadd) (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_of_num:num->nadd) (N:num)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:nadd")),4,3,9,13,12,15;
            (nadd_le:nadd->nadd->bool) (w:nadd)
            ((nadd_of_num:num->nadd) (N:num)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,9,13,12,16;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (w:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (N:num))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,9,13,12,17;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (N:num)))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC NADD_OF_NUM_MUL),4,3,9,13,12;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (N:num)))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,9,13,12,19;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (w:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (N:num))) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (N:num)))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,13,12,18,20;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (w:nadd))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_of_num:num->nadd) (N:num))")),4,3,9,13,12,21;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (w:nadd))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,9,13,12,22;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) (p:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (w:nadd)) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (w:nadd))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,13,12,23;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd) (p:num))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (w:nadd)")),4,3,9,13,12,24;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) (p:num))
            ((nadd_of_num:num->nadd) ((n:num) * (N:num))) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,9,13,12,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NADD_OF_NUM_LE]),4,3,9,13,12,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:nadd") STRIP_ASSUME_TAC)),4,3,9,11;
        !(r':num).
            (?(x:nadd).
                 (P:nadd->bool) (x:nadd) /\
                 (nadd_le:nadd->nadd->bool)
                 ((nadd_of_num:num->nadd) (r':num))
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 (x:nadd)))
            ==> (r':num) <= (n:num) * (N:num) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),4,3,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n * N")),4,3,9,27;
      ?(M:num).
          !(r':num).
              (?(x:nadd).
                   (P:nadd->bool) (x:nadd) /\
                   (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) (r':num))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (x:nadd)))
              ==> (r':num) <= (M:num) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_CHOOSE_TAC (parse_term "N:num") (SPEC (parse_term "m:nadd") NADD_ARCH)),4,3,8;
      (?(r':num) (x:nadd).
           (P:nadd->bool) (x:nadd) /\
           (nadd_le:nadd->nadd->bool)
           ((nadd_of_num:num->nadd) (r':num))
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) (n:num))
           (x:nadd))) /\
      (?(M:num).
           !(r':num).
               (?(x:nadd).
                    (P:nadd->bool) (x:nadd) /\
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_of_num:num->nadd) (r':num))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd)))
               ==> (r':num) <= (M:num)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM num_MAX]),4,3,29;
    !(r:num->num).
        (!(n:num) (r':num).
             (?(x:nadd).
                  (P:nadd->bool) (x:nadd) /\
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_of_num:num->nadd) (r':num))
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd)))
             ==> (r':num) <= (r:num->num) (n:num))
        ==> (!(n:num).
                 ?(x:nadd).
                     (P:nadd->bool) (x:nadd) /\
                     (nadd_le:nadd->nadd->bool)
                     ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     (x:nadd)))
        ==> (?(M:nadd).
                 (!(x:nadd).
                      (P:nadd->bool) (x:nadd)
                      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
                 (!(M':nadd).
                      (!(x:nadd).
                           (P:nadd->bool) (x:nadd)
                           ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                               (M':nadd))
                      ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [30]
    proof
      let r be num->num;
      (!(n:num) (x:nadd).
           (P:nadd->bool) (x:nadd)
           ==> (nadd_le:nadd->nadd->bool)
               ((nadd_mul:nadd->nadd->nadd)
                ((nadd_of_num:num->nadd) (n:num))
               (x:nadd))
               ((nadd_of_num:num->nadd)
               ((SUC:num->num) ((r:num->num) (n:num)))))
      ==> (!(n:num).
               ?(x:nadd).
                   (P:nadd->bool) (x:nadd) /\
                   (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (x:nadd)))
      ==> (?(M:nadd).
               (!(x:nadd).
                    (P:nadd->bool) (x:nadd)
                    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
               (!(M':nadd).
                    (!(x:nadd).
                         (P:nadd->bool) (x:nadd)
                         ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                             (M':nadd))
                    ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [31]
      proof
        assume !(n:num) (x:nadd).
                   (P:nadd->bool) (x:nadd)
                   ==> (nadd_le:nadd->nadd->bool)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (x:nadd))
                       ((nadd_of_num:num->nadd)
                       ((SUC:num->num) ((r:num->num) (n:num)))) [32];
        assume !(n:num).
                   ?(x:nadd).
                       (P:nadd->bool) (x:nadd) /\
                       (nadd_le:nadd->nadd->bool)
                       ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (x:nadd)) [33];
        !(i:num) (n:num).
            (i:num) * (r:num->num) (n:num) <=
            (n:num) * (r:num->num) (i:num) + (n:num) [34]
        proof
          let i n be num;
          !(x:nadd).
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd))
              ==> (P:nadd->bool) (x:nadd)
              ==> (i:num) * (r:num->num) (n:num) <=
                  (n:num) * (r:num->num) (i:num) + (n:num) [35]
          proof
            let x be nadd;
            assume (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (x:nadd)) [36];
            assume (P:nadd->bool) (x:nadd) [37];
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num))))
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num))) [38]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC NADD_OF_NUM_MUL),4,3,32,33,37,36;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NADD_EQ_SYM]),4,3,32,33,37,36,38;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,33,37,36,39;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num))))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,33,37,36,36;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) ((r:num->num) (n:num))))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd))) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,37,36,40,41;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd)
                ((i:num) * (r:num->num) (n:num)))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_of_num:num->nadd) ((r:num->num) (n:num)))")),4,3,32,33,37,36,42;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,37,36,43;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_of_num:num->nadd) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd) (i:num))) /\
            (nadd_eq:nadd->nadd->bool) (x:nadd) (x:nadd) [45]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [NADD_MUL_SYM; NADD_EQ_REFL]),4,3,32,33,37,36;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (i:num))
             ((nadd_of_num:num->nadd) (n:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (n:num))
             ((nadd_of_num:num->nadd) (i:num)))
            (x:nadd)) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_MUL_WELLDEF),4,3,32,33,37,36,45;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (i:num))
             ((nadd_of_num:num->nadd) (n:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (n:num))
             ((nadd_of_num:num->nadd) (i:num)))
            (x:nadd)) /\
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (n:num))
             ((nadd_of_num:num->nadd) (i:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [NADD_EQ_SYM] NADD_MUL_ASSOC]),4,3,32,33,37,36,46;
            ?(y:nadd).
                (nadd_eq:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (i:num))
                 ((nadd_of_num:num->nadd) (n:num)))
                (x:nadd))
                (y:nadd) /\
                (nadd_eq:nadd->nadd->bool) (y:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                (x:nadd))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_of_num:num->nadd) (i:num)))\n(x:nadd)")),4,3,32,33,37,36,47;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (i:num))
             ((nadd_of_num:num->nadd) (n:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),4,3,32,33,37,36,48;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (i:num))
             ((nadd_of_num:num->nadd) (n:num)))
            (x:nadd)) /\
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (i:num))
             ((nadd_of_num:num->nadd) (n:num)))
            (x:nadd))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NADD_MUL_ASSOC]),4,3,32,33,37,36,49;
            ?(y:nadd).
                (nadd_eq:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd)))
                (y:nadd) /\
                (nadd_eq:nadd->nadd->bool) (y:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                (x:nadd))) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_of_num:num->nadd) (n:num)))\n(x:nadd)")),4,3,32,33,37,36,50;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),4,3,32,33,37,36,51;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,33,37,36,52;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,33,37,36,37;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num))))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,33,37,36,54;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd))) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num))))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,37,36,53,55;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd)))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (i:num))))) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num)) (x:nadd))")),4,3,32,33,37,36,56;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num))))) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,37,36,57;
            (nadd_eq:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))))
            ((nadd_of_num:num->nadd)
            ((n:num) * (SUC:num->num) ((r:num->num) (i:num)))) [59]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [NADD_OF_NUM_MUL]),4,3,32,33,37,36;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))))
            ((nadd_of_num:num->nadd)
            ((n:num) * (SUC:num->num) ((r:num->num) (i:num)))) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,33,37,36,59;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))))
            ((nadd_of_num:num->nadd)
            ((n:num) + (n:num) * (r:num->num) (i:num))) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_SUC]),4,3,32,33,37,36,60;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))))
            ((nadd_of_num:num->nadd)
            ((n:num) * (r:num->num) (i:num) + (n:num))) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,33,37,36,61;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num))))) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            ((nadd_of_num:num->nadd)
            ((SUC:num->num) ((r:num->num) (i:num)))))
            ((nadd_of_num:num->nadd)
            ((n:num) * (r:num->num) (i:num) + (n:num))) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,37,36,58,62;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (i:num))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd)))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_of_num:num->nadd)
                ((n:num) * (r:num->num) (i:num) + (n:num))) [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_of_num:num->nadd) ((SUC:num->num) ((r:num->num) (i:num))))")),4,3,32,33,37,36,63;
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_of_num:num->nadd)
            ((n:num) * (r:num->num) (i:num) + (n:num))) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,37,36,64;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd))) /\
            (nadd_le:nadd->nadd->bool)
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (i:num))
            ((nadd_mul:nadd->nadd->nadd)
             ((nadd_of_num:num->nadd) (n:num))
            (x:nadd)))
            ((nadd_of_num:num->nadd)
            ((n:num) * (r:num->num) (i:num) + (n:num))) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,37,36,44,65;
            ?(y:nadd).
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd)
                ((i:num) * (r:num->num) (n:num)))
                (y:nadd) /\
                (nadd_le:nadd->nadd->bool) (y:nadd)
                ((nadd_of_num:num->nadd)
                ((n:num) * (r:num->num) (i:num) + (n:num))) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (x:nadd))")),4,3,32,33,37,36,66;
            (nadd_le:nadd->nadd->bool)
            ((nadd_of_num:num->nadd) ((i:num) * (r:num->num) (n:num)))
            ((nadd_of_num:num->nadd)
            ((n:num) * (r:num->num) (i:num) + (n:num))) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,37,36,67;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NADD_OF_NUM_LE]),4,3,32,33,37,36,68;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "x:nadd") STRIP_ASSUME_TAC)
     (SPEC (parse_term "n:num")))),4,3,32,33,35;
        !(n:num) (i:num).
            (i:num) * (r:num->num) (n:num) <=
            (n:num) * (r:num->num) (i:num) + (n:num) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,32,33,34;
        (!(n:num) (i:num).
             (i:num) * (r:num->num) (n:num) <=
             (n:num) * (r:num->num) (i:num) + (n:num))
        ==> (?(M:nadd).
                 (!(x:nadd).
                      (P:nadd->bool) (x:nadd)
                      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
                 (!(M':nadd).
                      (!(x:nadd).
                           (P:nadd->bool) (x:nadd)
                           ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                               (M':nadd))
                      ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [70]
        proof
          assume !(n:num) (i:num).
                     (i:num) * (r:num->num) (n:num) <=
                     (n:num) * (r:num->num) (i:num) + (n:num) [71];
          !(n:num) (i:num).
              (i:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [72]
          proof
            let n i be num;
            (i:num) * (r:num->num) (n:num) <=
            (n:num) * (r:num->num) (i:num) + (n:num) /\
            (n:num) * (r:num->num) (i:num) + (n:num) <=
            (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [73]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD]),4,3,32,33,71;
            ?(n':num).
                (i:num) * (r:num->num) (n:num) <= (n':num) /\
                (n':num) <=
                (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n * r(i:num) + n")),4,3,32,33,71,73;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,32,33,71,74;
          !(m:num) (n:num).
              (m:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (m:num) + (n:num) + (m:num) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "n:num"]),4,3,32,33,71,72;
          (!(m:num) (n:num).
               (m:num) * (r:num->num) (n:num) <=
               (n:num) * (r:num->num) (m:num) + (n:num) + (m:num)) /\
          (!(n:num) (m:num).
               (n:num) * (r:num->num) (m:num) <=
               (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,32,33,71,75;
          (!(m:num) (n:num).
               (m:num) * (r:num->num) (n:num) <=
               (n:num) * (r:num->num) (m:num) + (m:num) + (n:num)) /\
          (!(n:num) (m:num).
               (n:num) * (r:num->num) (m:num) <=
               (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC
  ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) (funpow 2 RAND_CONV)) [ADD_SYM]),4,3,32,33,71,76;
          (!(m:num) (n:num).
               (m:num) * (r:num->num) (n:num) <=
               (n:num) * (r:num->num) (m:num) + (m:num) + (n:num)) /\
          (!(m:num) (n:num).
               (n:num) * (r:num->num) (m:num) <=
               (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [SWAP_FORALL_THM]),4,3,32,33,71,77;
          !(m:num) (n:num).
              (m:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (m:num) + (m:num) + (n:num) /\
              (n:num) * (r:num->num) (m:num) <=
              (m:num) * (r:num->num) (n:num) + (m:num) + (n:num) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,3,32,33,71,78;
          !(m:num) (n:num).
              (m:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (m:num) + 1 * ((m:num) + (n:num)) /\
              (n:num) * (r:num->num) (m:num) <=
              (m:num) * (r:num->num) (n:num) + 1 * ((m:num) + (n:num)) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),4,3,32,33,71,79;
          ?(B:num).
              !(m:num) (n:num).
                  (m:num) * (r:num->num) (n:num) <=
                  (n:num) * (r:num->num) (m:num) +
                  (B:num) * ((m:num) + (n:num)) /\
                  (n:num) * (r:num->num) (m:num) <=
                  (m:num) * (r:num->num) (n:num) +
                  (B:num) * ((m:num) + (n:num)) [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,32,33,71,80;
          (is_nadd:(num->num)->bool) (r:num->num) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [is_nadd; DIST_LE_CASES]),4,3,32,33,71,81;
          (dest_nadd:nadd->num->num)
          ((mk_nadd:(num->num)->nadd) (r:num->num)) =
          (r:num->num) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM nadd_rep]),4,3,32,33,71,82;
          (dest_nadd:nadd->num->num)
          ((mk_nadd:(num->num)->nadd) (r:num->num)) =
          (r:num->num)
          ==> (!(x:nadd).
                   (P:nadd->bool) (x:nadd)
                   ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                       ((mk_nadd:(num->num)->nadd) (r:num->num))) /\
              (!(M':nadd).
                   (!(x:nadd).
                        (P:nadd->bool) (x:nadd)
                        ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                            (M':nadd))
                   ==> (nadd_le:nadd->nadd->bool)
                       ((mk_nadd:(num->num)->nadd) (r:num->num))
                       (M':nadd)) [84]
          proof
            assume (dest_nadd:nadd->num->num)
                   ((mk_nadd:(num->num)->nadd) (r:num->num)) =
                   (r:num->num) [85];
            !(x:nadd).
                (P:nadd->bool) (x:nadd)
                ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                    ((mk_nadd:(num->num)->nadd) (r:num->num)) [86]
            proof
              let x be nadd;
              assume (P:nadd->bool) (x:nadd) [87];
              !(n:num).
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd))
                  ((nadd_add:nadd->nadd->nadd)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   ((mk_nadd:(num->num)->nadd) (r:num->num)))
                  ((nadd_of_num:num->nadd) 2)) [88]
              proof
                let n be num;
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd))
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (n:num)))) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,33,71,85,87,87;
                !(i:num).
                    (n:num) <= (i:num)
                    ==> (r:num->num) (n:num) * (i:num) <=
                        ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [90]
                proof
                  let i be num;
                  assume (n:num) <= (i:num) [91];
                  (i:num) * (r:num->num) (n:num) <=
                  (n:num) * (r:num->num) (i:num) + (n:num) /\
                  (n:num) * (r:num->num) (i:num) + (n:num) <=
                  ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [92]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD_LCANCEL; ADD_CLAUSES]),4,3,32,33,71,85,87,91;
                  ?(n':num).
                      (i:num) * (r:num->num) (n:num) <= (n':num) /\
                      (n':num) <=
                      ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [93]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n * r(i:num) + n")),4,3,32,33,71,85,87,91,92;
                  (i:num) * (r:num->num) (n:num) <=
                  ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [94]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,32,33,71,85,87,91,93;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [MULT_SYM]),4,3,32,33,71,85,87,91,94;
                !(n':num).
                    (n:num) <= (n':num)
                    ==> (r:num->num) (n:num) * (n':num) <=
                        ((n:num) * (r:num->num) (n':num) + (n':num)) +
                        0 [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),4,3,32,33,71,85,87,90;
                ?(B:num) (N:num).
                    !(n':num).
                        (N:num) <= (n':num)
                        ==> (r:num->num) (n:num) * (n':num) <=
                            ((n:num) * (r:num->num) (n':num) +
                             (n':num)) +
                            (B:num) [97]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "n:num"]),4,3,32,33,71,85,87,96;
                ?(B:num).
                    !(n':num).
                        (r:num->num) (n:num) * (n':num) <=
                        ((n:num) * (r:num->num) (n':num) + (n':num)) +
                        (B:num) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [BOUNDS_IGNORE]),4,3,32,33,71,85,87,97;
                ?(B:num).
                    !(n':num).
                        (r:num->num) (n:num) * (n':num) <=
                        (B:num) +
                        (n:num) * (r:num->num) (n':num) +
                        (n':num) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,33,71,85,87,98;
                ?(B:num).
                    !(n':num).
                        (r:num->num) (n:num) * (n':num) <=
                        ((B:num) + (n:num) * (r:num->num) (n':num)) +
                        (n':num) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),4,3,32,33,71,85,87,99;
                ?(B:num).
                    !(n':num).
                        (r:num->num) (n:num) * (n':num) + 1 * (n':num) <=
                        (B:num) +
                        (n:num) * (r:num->num) (n':num) +
                        2 * (n':num) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_2; MULT_CLAUSES; ADD_ASSOC; LE_ADD_RCANCEL]),4,3,32,33,71,85,87,100;
                ?(B:num).
                    !(n':num).
                        (SUC:num->num) ((r:num->num) (n:num)) *
                        (n':num) <=
                        (B:num) +
                        (n:num) * (r:num->num) (n':num) +
                        2 * (n':num) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; RIGHT_ADD_DISTRIB]),4,3,32,33,71,85,87,101;
                ?(B:num).
                    !(n':num).
                        (SUC:num->num) ((r:num->num) (n:num)) *
                        (n':num) <=
                        ((n:num) * (r:num->num) (n':num) +
                         2 * (n':num)) +
                        (B:num) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,33,71,85,87,102;
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (n:num))))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 ((mk_nadd:(num->num)->nadd) (r:num->num)))
                ((nadd_of_num:num->nadd) 2)) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [nadd_le; NADD_ADD; NADD_MUL; NADD_OF_NUM]),4,3,32,33,71,85,87,103;
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd))
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (n:num)))) /\
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (n:num))))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 ((mk_nadd:(num->num)->nadd) (r:num->num)))
                ((nadd_of_num:num->nadd) 2)) [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,71,85,87,89,104;
                ?(y:nadd).
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    (y:nadd) /\
                    (nadd_le:nadd->nadd->bool) (y:nadd)
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     ((mk_nadd:(num->num)->nadd) (r:num->num)))
                    ((nadd_of_num:num->nadd) 2)) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_of_num:num->nadd) ((SUC:num->num) ((r:num->num) (n:num)))")),4,3,32,33,71,85,87,105;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,71,85,87,106;
              ?(z:nadd).
                  !(n:num).
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (x:nadd))
                      ((nadd_add:nadd->nadd->nadd)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       ((mk_nadd:(num->num)->nadd) (r:num->num)))
                      (z:nadd)) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(nadd_of_num:num->nadd) 2")),4,3,32,33,71,85,87,88;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_ARCH_LEMMA),4,3,32,33,71,85,87,107;
            !(z:nadd).
                (!(x:nadd).
                     (P:nadd->bool) (x:nadd)
                     ==> (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd))
                ==> (nadd_le:nadd->nadd->bool)
                    ((mk_nadd:(num->num)->nadd) (r:num->num))
                    (z:nadd) [109]
            proof
              let z be nadd;
              assume !(x:nadd).
                         (P:nadd->bool) (x:nadd)
                         ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                             (z:nadd) [110];
              !(n:num).
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  ((mk_nadd:(num->num)->nadd) (r:num->num)))
                  ((nadd_add:nadd->nadd->nadd)
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (z:nadd))
                  ((nadd_of_num:num->nadd) 1)) [111]
              proof
                let n be num;
                !(n':num).
                    (n:num) * (r:num->num) (n':num) <=
                    (r:num->num) (n:num) * (n':num) + (n':num) [112]
                proof
                  let n' be num;
                  (n:num) * (r:num->num) (n':num) <=
                  (n':num) * (r:num->num) (n:num) + (n':num) [113]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,32,33,71,85,110;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [MULT_SYM]),4,3,32,33,71,85,110,113;
                !(n':num).
                    (n:num) * (r:num->num) (n':num) <=
                    ((r:num->num) (n:num) * (n':num) + 1 * (n':num)) +
                    0 [114]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4,3,32,33,71,85,110,112;
                ?(B:num).
                    !(n':num).
                        (n:num) * (r:num->num) (n':num) <=
                        ((r:num->num) (n:num) * (n':num) +
                         1 * (n':num)) +
                        (B:num) [115]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,32,33,71,85,110,114;
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                ((mk_nadd:(num->num)->nadd) (r:num->num)))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                ((nadd_of_num:num->nadd) 1)) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [nadd_le; NADD_ADD; NADD_MUL; NADD_OF_NUM]),4,3,32,33,71,85,110,115;
                !(x:nadd).
                    (P:nadd->bool) (x:nadd) /\
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    ==> (nadd_le:nadd->nadd->bool)
                        ((nadd_of_num:num->nadd)
                        ((r:num->num) (n:num)))
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (z:nadd)) [117]
                proof
                  let x be nadd;
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd))
                  ==> (P:nadd->bool) (x:nadd)
                  ==> (nadd_le:nadd->nadd->bool)
                      ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (z:nadd)) [118]
                  proof
                    assume (nadd_le:nadd->nadd->bool)
                           ((nadd_of_num:num->nadd)
                           ((r:num->num) (n:num)))
                           ((nadd_mul:nadd->nadd->nadd)
                            ((nadd_of_num:num->nadd) (n:num))
                           (x:nadd)) [119];
                    assume (P:nadd->bool) (x:nadd) [120];
                    (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd) [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,33,71,85,110,120,119,120;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (z:nadd)) [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,33,71,85,110,120,119,121;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd)) /\
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (z:nadd)) [123]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,32,33,71,85,110,120,119,122;
                    ?(y:nadd).
                        (nadd_le:nadd->nadd->bool)
                        ((nadd_of_num:num->nadd)
                        ((r:num->num) (n:num)))
                        (y:nadd) /\
                        (nadd_le:nadd->nadd->bool) (y:nadd)
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (z:nadd)) [124]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (x:nadd)")),4,3,32,33,71,85,110,120,119,123;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,71,85,110,120,119,124;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN STRIP_ASSUME_TAC),4,3,32,33,71,85,110,118;
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (z:nadd)) [125] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "x:nadd") MP_TAC)
     (SPEC (parse_term "n:num")))),4,3,32,33,71,85,110,117;
                (nadd_le:nadd->nadd->bool)
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                ((nadd_of_num:num->nadd) 1))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 (z:nadd))
                ((nadd_of_num:num->nadd) 1)) [126]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NADD_LE_RADD]),4,3,32,33,71,85,110,125;
                (nadd_le:nadd->nadd->bool)
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                ((mk_nadd:(num->num)->nadd) (r:num->num)))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                ((nadd_of_num:num->nadd) 1)) /\
                (nadd_le:nadd->nadd->bool)
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                ((nadd_of_num:num->nadd) 1))
                ((nadd_add:nadd->nadd->nadd)
                 ((nadd_mul:nadd->nadd->nadd)
                  ((nadd_of_num:num->nadd) (n:num))
                 (z:nadd))
                ((nadd_of_num:num->nadd) 1)) [127]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,71,85,110,116,126;
                ?(y:nadd).
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    ((mk_nadd:(num->num)->nadd) (r:num->num)))
                    (y:nadd) /\
                    (nadd_le:nadd->nadd->bool) (y:nadd)
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     (z:nadd))
                    ((nadd_of_num:num->nadd) 1)) [128]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))\n((nadd_of_num:num->nadd) 1)")),4,3,32,33,71,85,110,127;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,33,71,85,110,128;
              ?(z':nadd).
                  !(n:num).
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      ((mk_nadd:(num->num)->nadd) (r:num->num)))
                      ((nadd_add:nadd->nadd->nadd)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (z:nadd))
                      (z':nadd)) [129]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(nadd_of_num:num->nadd) 1")),4,3,32,33,71,85,110,111;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_ARCH_LEMMA),4,3,32,33,71,85,110,129;
            !(M':nadd).
                (!(x:nadd).
                     (P:nadd->bool) (x:nadd)
                     ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M':nadd))
                ==> (nadd_le:nadd->nadd->bool)
                    ((mk_nadd:(num->num)->nadd) (r:num->num))
                    (M':nadd) [131]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:nadd")),4,3,32,33,71,85,109;
            (!(x:nadd).
                 (P:nadd->bool) (x:nadd)
                 ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                     ((mk_nadd:(num->num)->nadd) (r:num->num))) /\
            (!(M':nadd).
                 (!(x:nadd).
                      (P:nadd->bool) (x:nadd)
                      ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M':nadd))
                 ==> (nadd_le:nadd->nadd->bool)
                     ((mk_nadd:(num->num)->nadd) (r:num->num))
                     (M':nadd)) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,33,71,85,86,131;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,32,33,71,85,132;
          (!(x:nadd).
               (P:nadd->bool) (x:nadd)
               ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                   ((mk_nadd:(num->num)->nadd) (r:num->num))) /\
          (!(M':nadd).
               (!(x:nadd).
                    (P:nadd->bool) (x:nadd)
                    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M':nadd))
               ==> (nadd_le:nadd->nadd->bool)
                   ((mk_nadd:(num->num)->nadd) (r:num->num))
                   (M':nadd)) [133] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(dest_nadd:nadd->num->num) ((mk_nadd:(num->num)->nadd) (r:num->num)) =\n(r:num->num)")
  ASSUME_TAC),4,3,32,33,71,83,84;
          ?(M:nadd).
              (!(x:nadd).
                   (P:nadd->bool) (x:nadd)
                   ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
              (!(M':nadd).
                   (!(x:nadd).
                        (P:nadd->bool) (x:nadd)
                        ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                            (M':nadd))
                   ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd)) [134]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(mk_nadd:(num->num)->nadd) (r:num->num)")),4,3,32,33,71,133;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,32,33,71,134;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n i. i * r(n) <= n * r(i) + n") ASSUME_TAC),4,3,32,33,69,70;
      (!(n:num) (x:nadd).
           ~((P:nadd->bool) (x:nadd) /\
             (nadd_le:nadd->nadd->bool)
             ((nadd_of_num:num->nadd)
             ((SUC:num->num) ((r:num->num) (n:num))))
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (n:num))
             (x:nadd))))
      ==> (!(n:num).
               ?(x:nadd).
                   (P:nadd->bool) (x:nadd) /\
                   (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (x:nadd)))
      ==> (?(M:nadd).
               (!(x:nadd).
                    (P:nadd->bool) (x:nadd)
                    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
               (!(M':nadd).
                    (!(x:nadd).
                         (P:nadd->bool) (x:nadd)
                         ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                             (M':nadd))
                    ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [136] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o)
     ((o)
        ((o)
           ((o) ASSUME_TAC (GENL [parse_term "n:num"; parse_term "x:nadd"]))
           (MATCH_MP
              (ITAUT (parse_term "(a \\/ b) /\\ ~(c /\\ b) ==> c ==> a"))))
        (CONJ
           (SPECL
              [parse_term
                 "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (x:nadd)";
              parse_term
                "(nadd_of_num:num->nadd) ((SUC:num->num) ((r:num->num) (n:num)))"]
              NADD_LE_TOTAL))) SPEC_ALL)),4,3,31;
      (!(n:num).
           (?(x:nadd).
                (P:nadd->bool) (x:nadd) /\
                (nadd_le:nadd->nadd->bool)
                ((nadd_of_num:num->nadd)
                ((SUC:num->num) ((r:num->num) (n:num))))
                ((nadd_mul:nadd->nadd->nadd)
                 ((nadd_of_num:num->nadd) (n:num))
                (x:nadd)))
           ==> (SUC:num->num) ((r:num->num) (n:num)) <=
               (r:num->num) (n:num))
      ==> (!(n:num).
               ?(x:nadd).
                   (P:nadd->bool) (x:nadd) /\
                   (nadd_le:nadd->nadd->bool)
                   ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                   ((nadd_mul:nadd->nadd->nadd)
                    ((nadd_of_num:num->nadd) (n:num))
                   (x:nadd)))
      ==> (?(M:nadd).
               (!(x:nadd).
                    (P:nadd->bool) (x:nadd)
                    ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
               (!(M':nadd).
                    (!(x:nadd).
                         (P:nadd->bool) (x:nadd)
                         ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                             (M':nadd))
                    ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [137]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_SUC_LT; LT_REFL; NOT_EXISTS_THM]),4,3,136;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPECL [parse_term "n:num"; parse_term "SUC(r(n:num))"]))),4,3,137;
    (?(r:num->num).
         !(n:num).
             (?(x:nadd).
                  (P:nadd->bool) (x:nadd) /\
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd))) /\
             (!(r':num).
                  (?(x:nadd).
                       (P:nadd->bool) (x:nadd) /\
                       (nadd_le:nadd->nadd->bool)
                       ((nadd_of_num:num->nadd) (r':num))
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (x:nadd)))
                  ==> (r':num) <= (r:num->num) (n:num)))
    ==> (?(M:nadd).
             (!(x:nadd).
                  (P:nadd->bool) (x:nadd)
                  ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
             (!(M':nadd).
                  (!(x:nadd).
                       (P:nadd->bool) (x:nadd)
                       ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                           (M':nadd))
                  ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [138]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "DISCH_THEN\n  (X_CHOOSE_THEN (parse_term \"r:num->num\")\n     (fun th ->\n        let (th1, th2) = CONJ_PAIR (SPEC (parse_term \"n:num\") th) in\n        MAP_EVERY ((o) MP_TAC (GEN (parse_term \"n:num\"))) [th1; th2]))"),4,3,30;
    (!(n:num).
         ?(r:num).
             (?(x:nadd).
                  (P:nadd->bool) (x:nadd) /\
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_of_num:num->nadd) (r:num))
                  ((nadd_mul:nadd->nadd->nadd)
                   ((nadd_of_num:num->nadd) (n:num))
                  (x:nadd))) /\
             (!(r':num).
                  (?(x:nadd).
                       (P:nadd->bool) (x:nadd) /\
                       (nadd_le:nadd->nadd->bool)
                       ((nadd_of_num:num->nadd) (r':num))
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (x:nadd)))
                  ==> (r':num) <= (r:num)))
    ==> (?(M:nadd).
             (!(x:nadd).
                  (P:nadd->bool) (x:nadd)
                  ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
             (!(M':nadd).
                  (!(x:nadd).
                       (P:nadd->bool) (x:nadd)
                       ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                           (M':nadd))
                  ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [139]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SKOLEM_THM]),4,3,138;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(n:num).\n    ?(r:num).\n        (?(x:nadd).\n             (P:nadd->bool) (x:nadd) /\\\n             (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) (r:num))\n             ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n             (x:nadd))) /\\\n        (!(r':num).\n             (?(x:nadd).\n                  (P:nadd->bool) (x:nadd) /\\\n                  (nadd_le:nadd->nadd->bool)\n                  ((nadd_of_num:num->nadd) (r':num))\n                  ((nadd_mul:nadd->nadd->nadd)\n                   ((nadd_of_num:num->nadd) (n:num))\n                  (x:nadd)))\n             ==> (r':num) <= (r:num))")
  MP_TAC),4,3,5,139;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:nadd"))
     (X_CHOOSE_TAC (parse_term "m:nadd")))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A bit more on nearly-multiplicative functions.                            *)
(* ------------------------------------------------------------------------- *)

let NADD_UBOUND = Miz3_inline.prove
 (`!x. ?B N. !n. N <= n ==> fn x n <= B * n`,
  ("@binding:realax.ml:933:4:NADD_UBOUND:0", {miz|!(x:nadd).
    ?(B:num) (N:num).
        !(n:num).
            (N:num) <= (n:num)
            ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                (B:num) * (n:num) [1]
proof
  let x be nadd;
  !(A1:num) (A2:num).
      (!(n:num).
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
           (A1:num) * (n:num) + (A2:num))
      ==> (?(B:num) (N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (B:num) * (n:num)) [2]
  proof
    let A1 A2 be num;
    assume !(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (A1:num) * (n:num) + (A2:num) [3];
    !(n:num).
        1 <= (n:num)
        ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            ((A1:num) + (A2:num)) * (n:num) [4]
    proof
      let n be num;
      assume 1 <= (n:num) [5];
      (A2:num) * 1 <= (A2:num) * (n:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3,5;
      (A2:num) <= (A2:num) * (n:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (el 3 (CONJUNCTS MULT_CLAUSES))]),3,5,6;
      (A1:num) * (n:num) + (A2:num) <= ((A1:num) + (A2:num)) * (n:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL]),3,5,7;
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
      (A1:num) * (n:num) + (A2:num) /\
      (A1:num) * (n:num) + (A2:num) <= ((A1:num) + (A2:num)) * (n:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,8;
      ?(n':num).
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <= (n':num) /\
          (n':num) <= ((A1:num) + (A2:num)) * (n:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "A1 * n + A2")),3,5,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,10;
    ?(N:num).
        !(n:num).
            (N:num) <= (n:num)
            ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                ((A1:num) + (A2:num)) * (n:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "1")),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "A1 + A2")),3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_THEN (parse_term "A1:num") (X_CHOOSE_TAC (parse_term "A2:num"))
  (SPEC (parse_term "x:nadd") NADD_BOUND)),2;
|miz}));;

let NADD_NONZERO = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !n. N <= n ==> ~(fn x n = 0)`,
  ("@binding:realax.ml:944:4:NADD_NONZERO:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)) [1]
proof
  let x be nadd;
  !(A1:num) (A2:num).
      (!(n:num).
           (n:num) <=
           (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
           (A2:num))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) =
                         0)) [2]
  proof
    let A1 A2 be num;
    assume !(n:num).
               (n:num) <=
               (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
               (A2:num) [3];
    !(n:num).
        (A2:num) + 1 <= (n:num)
        ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [4]
    proof
      let n be num;
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0
      ==> (A2:num) + 1 <= (n:num)
      ==> (F:bool) [5]
      proof
        assume (dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0 [6];
        assume (A2:num) + 1 <= (n:num) [7];
        ((A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
         (A2:num)) +
        1 <=
        (n:num) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),7,6;
        ?(n:num).
            ((A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (A2:num)) +
            1 <=
            (n:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),7,6,8;
        (!(n:num).
             (n:num) <=
             (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (A2:num))
        ==> (F:bool) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_LE; GSYM LE_SUC_LT; ADD1]),7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),3,7,6,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT DISCH_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "A2 + 1")),3,4;
  (?(N:num) (B:num).
       !(n:num).
           (n:num) <=
           (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
           (B:num))
  ==> (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A1:num") (X_CHOOSE_TAC (parse_term "A2:num")))),2;
  (?(N:num).
       (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) 1)
       ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num))
       (x:nadd)))
  ==> (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_le; NADD_MUL; NADD_OF_NUM; MULT_CLAUSES]),11;
  (!(k:num).
       ?(N:num).
           (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) (k:num))
           ((nadd_mul:nadd->nadd->nadd)
            ((nadd_of_num:num->nadd) (N:num))
           (x:nadd)))
  ==> (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_ARCH_MULT))),13;
|miz}));;

let NADD_LBOUND = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?A N. !n. N <= n ==> n <= A * fn x n`,
  ("@binding:realax.ml:955:4:NADD_LBOUND:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(A:num) (N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (n:num) <=
                     (A:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [1]
proof
  let x be nadd;
  assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2];
  !(N:num).
      (!(n:num).
           (N:num) <= (n:num)
           ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0))
      ==> (?(A:num) (N':num).
               !(n:num).
                   (N':num) <= (n:num)
                   ==> (n:num) <=
                       (A:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [3]
  proof
    let N be num;
    assume !(n:num).
               (N:num) <= (n:num)
               ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [4];
    !(A1:num) (A2:num).
        (!(n:num).
             (n:num) <=
             (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (A2:num))
        ==> (?(A:num) (N:num).
                 !(n:num).
                     (N:num) <= (n:num)
                     ==> (n:num) <=
                         (A:num) *
                         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [5]
    proof
      let A1 A2 be num;
      assume !(n:num).
                 (n:num) <=
                 (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                 (A2:num) [6];
      !(n:num).
          (N:num) <= (n:num)
          ==> (n:num) <=
              ((A1:num) + (A2:num)) *
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [7]
      proof
        let n be num;
        ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)
        ==> (n:num) <=
            ((A1:num) + (A2:num)) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [8]
        proof
          assume ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [9];
          (SUC:num->num) 0 <=
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM NOT_LT; LT]),2,4,6,9;
          1 <= (dest_nadd:nadd->num->num) (x:nadd) (n:num) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (REWRITE_CONV [ARITH_SUC] (parse_term "SUC 0"))]),2,4,6,9,10;
          (A2:num) = 0 \/
          1 <= (dest_nadd:nadd->num->num) (x:nadd) (n:num) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),2,4,6,9,11;
          (A2:num) * 1 <=
          (A2:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),2,4,6,9,12;
          (A2:num) <=
          (A2:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (el 3 (CONJUNCTS MULT_CLAUSES))]),2,4,6,9,13;
          (n:num) <=
          (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (A2:num) /\
          (A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
          (A2:num) <=
          ((A1:num) + (A2:num)) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL]),2,4,6,9,14;
          ?(n':num).
              (n:num) <= (n':num) /\
              (n':num) <=
              ((A1:num) + (A2:num)) *
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(A1:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) + (A2:num)")),2,4,6,9,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),2,4,6,8;
      ?(N:num).
          !(n:num).
              (N:num) <= (n:num)
              ==> (n:num) <=
                  ((A1:num) + (A2:num)) *
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N:num")),2,4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "A1 + A2")),2,4,6,17;
    (?(N:num) (B:num).
         !(n:num).
             (n:num) <=
             (N:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
             (B:num))
    ==> (?(A:num) (N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (n:num) <=
                     (A:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A1:num") (X_CHOOSE_TAC (parse_term "A2:num")))),2,4,5;
    (?(N:num).
         (nadd_le:nadd->nadd->bool) ((nadd_of_num:num->nadd) 1)
         ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num))
         (x:nadd)))
    ==> (?(A:num) (N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (n:num) <=
                     (A:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [nadd_le; NADD_MUL; NADD_OF_NUM; MULT_CLAUSES]),2,4,18;
    (!(k:num).
         ?(N:num).
             (nadd_le:nadd->nadd->bool)
             ((nadd_of_num:num->nadd) (k:num))
             ((nadd_mul:nadd->nadd->nadd)
              ((nadd_of_num:num->nadd) (N:num))
             (x:nadd)))
    ==> (?(A:num) (N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (n:num) <=
                     (A:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),2,4,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_ARCH_MULT))),2,4,20;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) (X_CHOOSE_TAC (parse_term "N:num")) (MATCH_MP NADD_NONZERO))),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary function for the multiplicative inverse.                        *)
(* ------------------------------------------------------------------------- *)

let nadd_rinv = new_definition
 `nadd_rinv(x) = \n. (n * n) DIV (fn x n)`;;

let NADD_MUL_LINV_LEMMA0 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?A B. !n. nadd_rinv x n <= A * n + B`,
  ("@binding:realax.ml:979:4:NADD_MUL_LINV_LEMMA0:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(A:num) (B:num).
             !(n:num).
                 (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
                 (A:num) * (n:num) + (B:num)) [1]
proof
  let x be nadd;
  assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2];
  !(N:num) (A:num).
      (!(n:num).
           (N:num) <= (n:num)
           ==> (n:num) <=
               (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num))
      ==> (?(A':num) (B:num) (N':num).
               !(n:num).
                   (N':num) <= (n:num)
                   ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
                       (A':num) * (n:num) + (B:num)) [3]
  proof
    let N A be num;
    assume !(n:num).
               (N:num) <= (n:num)
               ==> (n:num) <=
                   (A:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) [4];
    !(n:num).
        (SUC:num->num) (N:num) <= (n:num)
        ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
            (A:num) * (n:num) + 0 [5]
    proof
      let n be num;
      assume (SUC:num->num) (N:num) <= (n:num) [6];
      (n:num) = 0
      ==> (SUC:num->num) (N:num) <= (n:num)
      ==> ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
           ((A:num) * (n:num)) * (n:num)) =
          ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
           (A:num) * (n:num) \/
           (n:num) = 0)
      ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (A:num) * (n:num) [7]
      proof
        assume (n:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE; NOT_SUC]),2,4,8;
      ~((n:num) = 0)
      ==> (SUC:num->num) (N:num) <= (n:num)
      ==> ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
           ((A:num) * (n:num)) * (n:num)) =
          ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
           (A:num) * (n:num) \/
           (n:num) = 0)
      ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (A:num) * (n:num) [9]
      proof
        assume ~((n:num) = 0) [10];
        (SUC:num->num) (N:num) <= (n:num)
        ==> ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
             ((A:num) * (n:num)) * (n:num)) =
            ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
             (A:num) * (n:num))
        ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
            (A:num) * (n:num) [11]
        proof
          assume (SUC:num->num) (N:num) <= (n:num) [12];
          (N:num) <= (SUC:num->num) (N:num) /\
          (SUC:num->num) (N:num) <= (n:num) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LE; LE_REFL]),2,4,10,12;
          ?(n':num). (N:num) <= (n':num) /\ (n':num) <= (n:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC N")),2,4,10,12,13;
          (N:num) <= (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,10,12,14;
          (n:num) <=
          (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,10,12,15;
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) = 0 \/
          (n:num) <=
          (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),2,4,10,12,16;
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0
          ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
              (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
              (n:num) * (n:num) [18]
          proof
            assume (dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0 [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0; nadd_rinv]),2,4,10,12,19;
          ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)
          ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
              (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
              (n:num) * (n:num) [20]
          proof
            assume ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [21];
            ((n:num) * (n:num)) DIV
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            ((n:num) * (n:num)) DIV
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
            ((n:num) * (n:num)) MOD
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [LE_ADD]),2,4,10,12,21;
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
            ((n:num) * (n:num)) DIV
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            ((n:num) * (n:num)) DIV
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
            ((n:num) * (n:num)) MOD
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [MULT_SYM]),2,4,10,12,21,22;
            (!(m:num).
                 (m:num) =
                 (m:num) DIV
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                 (m:num) MOD
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) /\
                 (m:num) MOD
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num))
            ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                ((n:num) * (n:num)) DIV
                (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                (n:num) * (n:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun t -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (SPEC_ALL t)])),2,4,10,12,21,23;
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
            ((n:num) * (n:num)) DIV
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (n:num) * (n:num) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION))),2,4,10,12,21,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0; nadd_rinv]),2,4,10,12,21,25;
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (n:num) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0")),2,4,10,12,18,20;
          (A:num) = 0 \/
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (n:num) * (n:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),2,4,10,12,26;
          ((A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          ((A:num) * (n:num)) * (n:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC; LE_MULT_LCANCEL]),2,4,10,12,27;
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) *
          (A:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((A:num) * (n:num)) * (n:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [MULT_SYM]),2,4,10,12,28;
          ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) = 0 \/
           (n:num) <=
           (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) *
          (A:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((A:num) * (n:num)) * (n:num) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,10,12,17,29;
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) *
          (A:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) /\
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) *
          (A:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((A:num) * (n:num)) * (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),2,4,10,12,30;
          ?(n':num).
              (nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
              (n':num) /\
              (n':num) <= ((A:num) * (n:num)) * (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_rinv:nadd->num->num) (x:nadd) (n:num) *\n(A:num) *\n(dest_nadd:nadd->num->num) (x:nadd) (n:num)")),2,4,10,12,31;
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
          ((A:num) * (n:num)) * (n:num) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,10,12,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),2,4,10,12,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LE; NOT_SUC]),2,4,10,11;
      (SUC:num->num) (N:num) <= (n:num)
      ==> ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
           ((A:num) * (n:num)) * (n:num)) =
          ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
           (A:num) * (n:num) \/
           (n:num) = 0)
      ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (A:num) * (n:num) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4,7,9;
      ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) * (n:num) <=
       ((A:num) * (n:num)) * (n:num)) =
      ((nadd_rinv:nadd->num->num) (x:nadd) (n:num) <= (A:num) * (n:num) \/
       (n:num) = 0)
      ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (A:num) * (n:num) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC N <= n")),2,4,6,34;
      (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <= (A:num) * (n:num) [36] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "nadd_rinv x n"; parse_term "A * n"; parse_term "n:num"]
     LE_MULT_RCANCEL)),2,4,6,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),2,4,6,36;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A:num"; parse_term "0"; parse_term "SUC N"]),2,4,5;
  (?(A:num) (N:num).
       !(n:num).
           (N:num) <= (n:num)
           ==> (n:num) <=
               (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num))
  ==> (?(A:num) (B:num) (N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
                   (A:num) * (n:num) + (B:num)) [38]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A:num") (X_CHOOSE_TAC (parse_term "N:num")))),2,3;
  ?(A:num) (B:num) (N:num).
      !(n:num).
          (N:num) <= (n:num)
          ==> (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
              (A:num) * (n:num) + (B:num) [39]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_LBOUND))),2,38;
qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [BOUNDS_IGNORE]),2,39;
|miz}));;

let NADD_MUL_LINV_LEMMA1 = Miz3_inline.prove
 (`!x n. ~(fn x n = 0) ==> dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  ("@binding:realax.ml:1002:4:NADD_MUL_LINV_LEMMA1:0", {miz|!(x:nadd) (n:num).
    ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0)
    ==> (dist:num#num->num)
        ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
         (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (n:num)) <=
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) [1]
proof
  let x be nadd;
  let n be num;
  ((n:num) * (n:num)) MOD (dest_nadd:nadd->num->num) (x:nadd) (n:num) <
  (dest_nadd:nadd->num->num) (x:nadd) (n:num)
  ==> (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       ((n:num) * (n:num)) DIV
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       ((n:num) * (n:num)) MOD
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) [2]
  proof
    assume ((n:num) * (n:num)) MOD
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) <
           (dest_nadd:nadd->num->num) (x:nadd) (n:num) [3];
    ((n:num) * (n:num)) MOD (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
    (dest_nadd:nadd->num->num) (x:nadd) (n:num) [4]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LT_IMP_LE),3,3;
    (dist:num#num->num)
    (((n:num) * (n:num)) DIV
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
     (dest_nadd:nadd->num->num) (x:nadd) (n:num),
     ((n:num) * (n:num)) DIV
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
     ((n:num) * (n:num)) MOD
     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
    (dest_nadd:nadd->num->num) (x:nadd) (n:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIST_RADD_0]),3,4;
    (dist:num#num->num)
    ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
     ((n:num) * (n:num)) DIV
     (dest_nadd:nadd->num->num) (x:nadd) (n:num),
     ((n:num) * (n:num)) DIV
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
     (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
     ((n:num) * (n:num)) MOD
     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
    (dest_nadd:nadd->num->num) (x:nadd) (n:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [MULT_SYM]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nadd_rinv]),3,6;
  (!(m:num).
       (m:num) =
       (m:num) DIV (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
       (m:num) MOD (dest_nadd:nadd->num->num) (x:nadd) (n:num) /\
       (m:num) MOD (dest_nadd:nadd->num->num) (x:nadd) (n:num) <
       (dest_nadd:nadd->num->num) (x:nadd) (n:num))
  ==> (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (n:num) * (n:num)) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) (SPEC (parse_term "n * n")))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVISION))),7;
|miz}));;

let NADD_MUL_LINV_LEMMA2 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !n. N <= n ==>
         dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  ("@binding:realax.ml:1011:4:NADD_MUL_LINV_LEMMA2:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) * (n:num)) <=
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [1]
proof
  let x be nadd;
  !(N:num).
      (!(n:num).
           (N:num) <= (n:num)
           ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0))
      ==> (?(N':num).
               !(n:num).
                   (N':num) <= (n:num)
                   ==> (dist:num#num->num)
                       ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) * (n:num)) <=
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [2]
  proof
    let N be num;
    assume !(n:num).
               (N:num) <= (n:num)
               ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [3];
    !(n:num).
        (N:num) <= (n:num)
        ==> (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
             (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [4]
    proof
      let n be num;
      assume (N:num) <= (n:num) [5];
      ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0) [6]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NADD_MUL_LINV_LEMMA1),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N:num")),3,4;
  (?(N:num).
       !(n:num).
           (N:num) <= (n:num)
           ==> ~((dest_nadd:nadd->num->num) (x:nadd) (n:num) = 0))
  ==> (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) * (n:num)) <=
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_NONZERO))),7;
|miz}));;

let NADD_MUL_LINV_LEMMA3 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !m n. N <= n ==>
        dist(m * fn x m * fn x n * nadd_rinv(x) n,
             m * fn x m * n * n) <= m * fn x m * fn x n`,
  ("@binding:realax.ml:1019:4:NADD_MUL_LINV_LEMMA3:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(N:num).
             !(m:num) (n:num).
                 (N:num) <= (n:num)
                 ==> (dist:num#num->num)
                     ((m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                      (n:num) *
                      (n:num)) <=
                     (m:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [1]
proof
  let x be nadd;
  !(N:num).
      (!(n:num).
           (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (n:num)) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num))
      ==> (?(N':num).
               !(m:num) (n:num).
                   (N':num) <= (n:num)
                   ==> (dist:num#num->num)
                       ((m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                        (n:num) *
                        (n:num)) <=
                       (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [2]
  proof
    let N be num;
    assume !(n:num).
               (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) * (n:num)) <=
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) [3];
    !(m:num) (n:num).
        (N:num) <= (n:num)
        ==> (dist:num#num->num)
            ((m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
             (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (n:num) *
             (n:num)) <=
            (m:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) [4]
    proof
      let m n be num;
      assume (N:num) <= (n:num) [5];
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (n:num) * (n:num)) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) [6]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,5;
      (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) = 0 \/
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (n:num) * (n:num)) <=
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),3,5,6;
      ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) *
      (dist:num#num->num)
      ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (n:num) * (n:num)) <=
      ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) *
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DIST_LMUL; MULT_ASSOC]),3,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N:num")),3,4;
  (?(N:num).
       !(n:num).
           (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (n:num)) <=
               (dest_nadd:nadd->num->num) (x:nadd) (n:num))
  ==> (?(N:num).
           !(m:num) (n:num).
               (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (n:num) *
                    (n:num)) <=
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA2))),9;
|miz}));;

let NADD_MUL_LINV_LEMMA4 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
          (m * n) * dist(m * fn x n,n * fn x m) + (fn x m * fn x n) * (m + n)`,
  ("@binding:realax.ml:1029:4:NADD_MUL_LINV_LEMMA4:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(N:num).
             !(m:num) (n:num).
                 (N:num) <= (m:num) /\ (N:num) <= (n:num)
                 ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     ((m:num) * (n:num)) *
                     (dist:num#num->num)
                     ((m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                     ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                     ((m:num) + (n:num))) [1]
proof
  let x be nadd;
  !(N:num).
      (!(m:num) (n:num).
           (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (n:num) *
                (n:num)) <=
               (m:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (n:num))
      ==> (?(N':num).
               !(m:num) (n:num).
                   (N':num) <= (m:num) /\ (N':num) <= (n:num)
                   ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                       (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       ((m:num) * (n:num)) *
                       (dist:num#num->num)
                       ((m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                       ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                       ((m:num) + (n:num))) [2]
  proof
    let N be num;
    assume !(m:num) (n:num).
               (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (n:num) *
                    (n:num)) <=
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) [3];
    !(m:num) (n:num).
        (N:num) <= (n:num)
        ==> (N:num) <= (m:num)
        ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            ((m:num) * (n:num)) *
            (dist:num#num->num)
            ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
            ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
            ((m:num) + (n:num)) [4]
    proof
      let m n be num;
      assume (N:num) <= (n:num) [5];
      assume (N:num) <= (m:num) [6];
      ((dist:num#num->num)
       ((m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
        (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (n:num) *
        (n:num)) <=
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) =
      ((dist:num#num->num)
       (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (m:num) *
        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
        ((m:num) * (n:num)) *
        (n:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
       ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (m:num)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_AC]),3,6,5;
      (dist:num#num->num)
      ((m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (n:num) *
       (n:num)) <=
      (m:num) *
      (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
      (dest_nadd:nadd->num->num) (x:nadd) (n:num)
      ==> (dist:num#num->num)
          (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
           (m:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           ((m:num) * (n:num)) *
           (n:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          (m:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),3,6,5,7;
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (m:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       ((m:num) * (n:num)) *
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (m:num) [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ANTE_RES_THEN ((o) MP_TAC (SPEC (parse_term "m:num")))
  (ASSUME (parse_term "N <= n"))),3,6,5,8;
      ((dist:num#num->num)
       ((n:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
        (n:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
        (m:num) *
        (m:num)) <=
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num)) =
      ((dist:num#num->num)
       (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (n:num) *
        (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
        ((m:num) * (n:num)) *
        (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
       ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (n:num)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_AC]),3,6,5;
      (dist:num#num->num)
      ((n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
       (m:num) *
       (m:num)) <=
      (n:num) *
      (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
      (dest_nadd:nadd->num->num) (x:nadd) (m:num)
      ==> (dist:num#num->num)
          (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
           (n:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
           ((m:num) * (n:num)) *
           (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),3,6,5,10;
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
       ((m:num) * (n:num)) *
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (n:num) [12] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ANTE_RES_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))
  (ASSUME (parse_term "N <= m"))),3,6,5,11;
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (m:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       ((m:num) * (n:num)) *
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (m:num) /\
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
       ((m:num) * (n:num)) *
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (n:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,6,5,9,12;
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (m:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
      (dist:num#num->num)
      (((m:num) * (n:num)) *
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num),
       ((m:num) * (n:num)) *
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) +
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (m:num) +
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (n:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DIST_TRIANGLES_LE),3,6,5,13;
      (dist:num#num->num)
      (((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (m:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
       (n:num) *
       (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
      (dist:num#num->num)
      (((m:num) * (n:num)) *
       (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num),
       ((m:num) * (n:num)) *
       (n:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (m:num) +
      ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
       (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
      (n:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [DIST_SYM]),3,6,5,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DIST_LMUL; LEFT_ADD_DISTRIB]),3,6,5,15;
    !(m:num) (n:num).
        (N:num) <= (m:num) /\ (N:num) <= (n:num)
        ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            ((m:num) * (n:num)) *
            (dist:num#num->num)
            ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
            ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
            ((m:num) + (n:num)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N:num")),3,16;
  (?(N:num).
       !(m:num) (n:num).
           (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (n:num) *
                (n:num)) <=
               (m:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (n:num))
  ==> (?(N:num).
           !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   ((m:num) * (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                   ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   ((m:num) + (n:num))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N:num"))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA3))),17;
|miz}));;

let NADD_MUL_LINV_LEMMA5 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  ("@binding:realax.ml:1042:4:NADD_MUL_LINV_LEMMA5:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(B:num) (N:num).
             !(m:num) (n:num).
                 (N:num) <= (m:num) /\ (N:num) <= (n:num)
                 ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                      (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (B:num) *
                     ((m:num) * (n:num)) *
                     ((m:num) + (n:num))) [1]
proof
  let x be nadd;
  !(N1:num).
      (!(m:num) (n:num).
           (N1:num) <= (m:num) /\ (N1:num) <= (n:num)
           ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               ((m:num) * (n:num)) *
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
               ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               ((m:num) + (n:num)))
      ==> (?(B:num) (N:num).
               !(m:num) (n:num).
                   (N:num) <= (m:num) /\ (N:num) <= (n:num)
                   ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                        (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                       (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       (B:num) *
                       ((m:num) * (n:num)) *
                       ((m:num) + (n:num))) [2]
  proof
    let N1 be num;
    assume !(m:num) (n:num).
               (N1:num) <= (m:num) /\ (N1:num) <= (n:num)
               ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   ((m:num) * (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
                   ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   ((m:num) + (n:num)) [3];
    !(B1:num).
        (!(m:num) (n:num).
             (dist:num#num->num)
             ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
              (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
             (B1:num) * ((m:num) + (n:num)))
        ==> (?(B:num) (N:num).
                 !(m:num) (n:num).
                     (N:num) <= (m:num) /\ (N:num) <= (n:num)
                     ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                          (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                         (dist:num#num->num)
                         ((m:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                          (n:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                         (B:num) *
                         ((m:num) * (n:num)) *
                         ((m:num) + (n:num))) [4]
    proof
      let B1 be num;
      assume !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
                 (B1:num) * ((m:num) + (n:num)) [5];
      !(N2:num) (B2:num).
          (!(n:num).
               (N2:num) <= (n:num)
               ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (B2:num) * (n:num))
          ==> (?(B:num) (N:num).
                   !(m:num) (n:num).
                       (N:num) <= (m:num) /\ (N:num) <= (n:num)
                       ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                           (dist:num#num->num)
                           ((m:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                            (n:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                           (B:num) *
                           ((m:num) * (n:num)) *
                           ((m:num) + (n:num))) [6]
      proof
        let N2 B2 be num;
        assume !(n:num).
                   (N2:num) <= (n:num)
                   ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                       (B2:num) * (n:num) [7];
        !(m:num) (n:num).
            (N1:num) + (N2:num) <= (n:num)
            ==> (N1:num) + (N2:num) <= (m:num)
            ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                ((B1:num) + (B2:num) * (B2:num)) *
                ((m:num) * (n:num)) *
                ((m:num) + (n:num)) [8]
        proof
          let m n be num;
          assume (N1:num) + (N2:num) <= (n:num) [9];
          assume (N1:num) + (N2:num) <= (m:num) [10];
          (N1:num) <= (N1:num) + (N2:num) /\
          (N1:num) + (N2:num) <= (m:num) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),3,5,7,10,9;
          ?(n:num). (N1:num) <= (n:num) /\ (n:num) <= (m:num) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),3,5,7,10,9,11;
          (N1:num) <= (m:num) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10,9,12;
          (N1:num) <= (N1:num) + (N2:num) /\
          (N1:num) + (N2:num) <= (n:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),3,5,7,10,9;
          ?(n':num). (N1:num) <= (n':num) /\ (n':num) <= (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),3,5,7,10,9,14;
          (N1:num) <= (n:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10,9,15;
          (N1:num) <= (m:num) /\ (N1:num) <= (n:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,7,10,9,13,16;
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,7,10,9,17;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          ((m:num) * (n:num)) * (B1:num) * ((m:num) + (n:num)) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3,5,7,10,9;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          ((m:num) * (n:num)) * ((m:num) + (n:num)) * (B1:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC (funpow 2 RAND_CONV) [MULT_SYM]),3,5,7,10,9,19;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          (((m:num) * (n:num)) * ((m:num) + (n:num))) * (B1:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM MULT_ASSOC]),3,5,7,10,9,20;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,5,7,10,9,21;
          (N2:num) <= (N1:num) + (N2:num) /\
          (N1:num) + (N2:num) <= (m:num) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),3,5,7,10,9;
          ?(n:num). (N2:num) <= (n:num) /\ (n:num) <= (m:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),3,5,7,10,9,23;
          (N2:num) <= (m:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10,9,24;
          (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
          (B2:num) * (m:num) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,7,10,9,25;
          (N2:num) <= (N1:num) + (N2:num) /\
          (N1:num) + (N2:num) <= (n:num) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),3,5,7,10,9;
          ?(n':num). (N2:num) <= (n':num) /\ (n':num) <= (n:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),3,5,7,10,9,27;
          (N2:num) <= (n:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10,9,28;
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (B2:num) * (n:num) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,5,7,10,9,29;
          (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
          (B2:num) * (m:num) /\
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (B2:num) * (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,7,10,9,26,30;
          (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B2:num) * (m:num)) * (B2:num) * (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),3,5,7,10,9,31;
          (dest_nadd:nadd->num->num) (x:nadd) (m:num) *
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          ((B2:num) * (m:num)) * (B2:num) * (n:num) \/
          (m:num) + (n:num) = 0 [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),3,5,7,10,9,32;
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          (((B2:num) * (m:num)) * (B2:num) * (n:num)) *
          ((m:num) + (n:num)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),3,5,7,10,9,33;
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          ((B2:num) * (B2:num)) *
          ((m:num) * (n:num)) *
          ((m:num) + (n:num)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC MULT_AC (parse_term "(a * b) * (c * d) * e = ((a * c) * (b * d)) * e")]),3,5,7,10,9,34;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) <=
          (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) /\
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          ((B2:num) * (B2:num)) *
          ((m:num) * (n:num)) *
          ((m:num) + (n:num)) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,7,10,9,22,35;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) +
          ((B2:num) * (B2:num)) *
          ((m:num) * (n:num)) *
          ((m:num) + (n:num)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,5,7,10,9,36;
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          ((B1:num) + (B2:num) * (B2:num)) *
          ((m:num) * (n:num)) *
          ((m:num) + (n:num)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),3,5,7,10,9,37;
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) /\
          ((m:num) * (n:num)) *
          (dist:num#num->num)
          ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
          ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
           (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
          ((m:num) + (n:num)) <=
          ((B1:num) + (B2:num) * (B2:num)) *
          ((m:num) * (n:num)) *
          ((m:num) + (n:num)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,7,10,9,18,38;
          ?(n':num).
              ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
               (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              (n':num) /\
              (n':num) <=
              ((B1:num) + (B2:num) * (B2:num)) *
              ((m:num) * (n:num)) *
              ((m:num) + (n:num)) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "((m:num) * (n:num)) *\n(dist:num#num->num)\n((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),\n (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +\n((dest_nadd:nadd->num->num) (x:nadd) (m:num) *\n (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *\n((m:num) + (n:num))")),3,5,7,10,9,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7,10,9,40;
        !(m:num) (n:num).
            (N1:num) + (N2:num) <= (m:num) /\
            (N1:num) + (N2:num) <= (n:num)
            ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                ((B1:num) + (B2:num) * (B2:num)) *
                ((m:num) * (n:num)) *
                ((m:num) + (n:num)) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),3,5,7,8;
        ?(N:num).
            !(m:num) (n:num).
                (N:num) <= (m:num) /\ (N:num) <= (n:num)
                ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                    (dist:num#num->num)
                    ((m:num) *
                     (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                     (n:num) *
                     (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                    ((B1:num) + (B2:num) * (B2:num)) *
                    ((m:num) * (n:num)) *
                    ((m:num) + (n:num)) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),3,5,7,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "B1 + B2 * B2")),3,5,7,42;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (X_CHOOSE_THEN (parse_term "B2:num") (X_CHOOSE_TAC (parse_term "N2:num"))
  (SPEC (parse_term "x:nadd") NADD_UBOUND)),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_TAC (parse_term "B1:num") (SPEC (parse_term "x:nadd") NADD_CAUCHY)),3,4;
  (?(N:num).
       !(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               ((m:num) * (n:num)) *
               (dist:num#num->num)
               ((m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) +
               ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               ((m:num) + (n:num)))
  ==> (?(B:num) (N:num).
           !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N1:num"))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA4))),43;
|miz}));;

let NADD_MUL_LINV_LEMMA6 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (m * n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  ("@binding:realax.ml:1073:4:NADD_MUL_LINV_LEMMA6:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(B:num) (N:num).
             !(m:num) (n:num).
                 (N:num) <= (m:num) /\ (N:num) <= (n:num)
                 ==> ((m:num) * (n:num)) *
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (B:num) *
                     ((m:num) * (n:num)) *
                     ((m:num) + (n:num))) [1]
proof
  let x be nadd;
  assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2];
  !(N1:num) (B1:num).
      (!(m:num) (n:num).
           (N1:num) <= (m:num) /\ (N1:num) <= (n:num)
           ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)))
      ==> (?(B:num) (N:num).
               !(m:num) (n:num).
                   (N:num) <= (m:num) /\ (N:num) <= (n:num)
                   ==> ((m:num) * (n:num)) *
                       (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       (B:num) *
                       ((m:num) * (n:num)) *
                       ((m:num) + (n:num))) [3]
  proof
    let N1 B1 be num;
    assume !(m:num) (n:num).
               (N1:num) <= (m:num) /\ (N1:num) <= (n:num)
               ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) [4];
    !(N2:num) (B2:num).
        (!(n:num).
             (N2:num) <= (n:num)
             ==> (n:num) <=
                 (B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num))
        ==> (?(B:num) (N:num).
                 !(m:num) (n:num).
                     (N:num) <= (m:num) /\ (N:num) <= (n:num)
                     ==> ((m:num) * (n:num)) *
                         (dist:num#num->num)
                         ((m:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                          (n:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                         (B:num) *
                         ((m:num) * (n:num)) *
                         ((m:num) + (n:num))) [5]
    proof
      let N2 B2 be num;
      assume !(n:num).
                 (N2:num) <= (n:num)
                 ==> (n:num) <=
                     (B2:num) *
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) [6];
      !(m:num) (n:num).
          (N1:num) + (N2:num) <= (n:num)
          ==> (N1:num) + (N2:num) <= (m:num)
          ==> ((m:num) * (n:num)) *
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((B1:num) * (B2:num) * (B2:num)) *
              ((m:num) * (n:num)) *
              ((m:num) + (n:num)) [7]
      proof
        let m n be num;
        assume (N1:num) + (N2:num) <= (n:num) [8];
        assume (N1:num) + (N2:num) <= (m:num) [9];
        (N2:num) <= (N1:num) + (N2:num) /\
        (N1:num) + (N2:num) <= (m:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),2,4,6,9,8;
        ?(n:num). (N2:num) <= (n:num) /\ (n:num) <= (m:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),2,4,6,9,8,10;
        (N2:num) <= (m:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,8,11;
        (m:num) <=
        (B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,9,8,12;
        (N2:num) <= (N1:num) + (N2:num) /\
        (N1:num) + (N2:num) <= (n:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),2,4,6,9,8;
        ?(n':num). (N2:num) <= (n':num) /\ (n':num) <= (n:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),2,4,6,9,8,14;
        (N2:num) <= (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,8,15;
        (n:num) <=
        (B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,9,8,16;
        (m:num) <=
        (B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) /\
        (n:num) <=
        (B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,6,9,8,13,17;
        (m:num) * (n:num) <=
        ((B2:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)) *
        (B2:num) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),2,4,6,9,8,18;
        (m:num) * (n:num) <=
        (((B2:num) * (B2:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC MULT_AC (parse_term "((a * b) * c) * d = (a * c) * (b * d)")]),2,4,6,9,8,19;
        (m:num) * (n:num) <=
        (((B2:num) * (B2:num)) *
         (dest_nadd:nadd->num->num) (x:nadd) (m:num)) *
        (dest_nadd:nadd->num->num) (x:nadd) (n:num) \/
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) =
        0 [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),2,4,6,9,8,20;
        ((m:num) * (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((B2:num) * (B2:num)) *
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC; LE_MULT_RCANCEL]),2,4,6,9,8,21;
        (N1:num) <= (N1:num) + (N2:num) /\
        (N1:num) + (N2:num) <= (m:num) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),2,4,6,9,8;
        ?(n:num). (N1:num) <= (n:num) /\ (n:num) <= (m:num) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),2,4,6,9,8,23;
        (N1:num) <= (m:num) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,8,24;
        (N1:num) <= (N1:num) + (N2:num) /\
        (N1:num) + (N2:num) <= (n:num) [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD; LE_ADDR]),2,4,6,9,8;
        ?(n':num). (N1:num) <= (n':num) /\ (n':num) <= (n:num) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),2,4,6,9,8,26;
        (N1:num) <= (n:num) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,8,27;
        (N1:num) <= (m:num) /\ (N1:num) <= (n:num) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,6,9,8,25,28;
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,9,8,29;
        (B2:num) * (B2:num) = 0 \/
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        (B1:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),2,4,6,9,8,30;
        ((B2:num) * (B2:num)) *
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((B2:num) * (B2:num)) *
        (B1:num) *
        ((m:num) * (n:num)) *
        ((m:num) + (n:num)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),2,4,6,9,8,31;
        ((B2:num) * (B2:num)) *
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((B1:num) * (B2:num) * (B2:num)) *
        ((m:num) * (n:num)) *
        ((m:num) + (n:num)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC MULT_AC
     (parse_term "(a * b * c) * (d * e) * f = (b * c) * (a * (d * e) * f)")]),2,4,6,9,8,32;
        ((m:num) * (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((B2:num) * (B2:num)) *
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) /\
        ((B2:num) * (B2:num)) *
        ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
         (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((B1:num) * (B2:num) * (B2:num)) *
        ((m:num) * (n:num)) *
        ((m:num) + (n:num)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,6,9,8,22,33;
        ?(n':num).
            ((m:num) * (n:num)) *
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (n':num) /\
            (n':num) <=
            ((B1:num) * (B2:num) * (B2:num)) *
            ((m:num) * (n:num)) *
            ((m:num) + (n:num)) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "((B2:num) * (B2:num)) *\n((dest_nadd:nadd->num->num) (x:nadd) (m:num) *\n (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *\n(dist:num#num->num)\n((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),\n (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num))")),2,4,6,9,8,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,8,35;
      !(m:num) (n:num).
          (N1:num) + (N2:num) <= (m:num) /\
          (N1:num) + (N2:num) <= (n:num)
          ==> ((m:num) * (n:num)) *
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((B1:num) * (B2:num) * (B2:num)) *
              ((m:num) * (n:num)) *
              ((m:num) + (n:num)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),2,4,6,7;
      ?(N:num).
          !(m:num) (n:num).
              (N:num) <= (m:num) /\ (N:num) <= (n:num)
              ==> ((m:num) * (n:num)) *
                  (dist:num#num->num)
                  ((m:num) *
                   (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                   (n:num) *
                   (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                  ((B1:num) * (B2:num) * (B2:num)) *
                  ((m:num) * (n:num)) *
                  ((m:num) + (n:num)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2")),2,4,6,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "B1 * B2 * B2")),2,4,6,37;
    (?(A:num) (N:num).
         !(n:num).
             (N:num) <= (n:num)
             ==> (n:num) <=
                 (A:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num))
    ==> (?(B:num) (N:num).
             !(m:num) (n:num).
                 (N:num) <= (m:num) /\ (N:num) <= (n:num)
                 ==> ((m:num) * (n:num)) *
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (B:num) *
                     ((m:num) * (n:num)) *
                     ((m:num) + (n:num))) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "B2:num") (X_CHOOSE_TAC (parse_term "N2:num")))),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_LBOUND))),2,4,38;
  (?(B:num) (N:num).
       !(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> ((dest_nadd:nadd->num->num) (x:nadd) (m:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)))
  ==> (?(B:num) (N:num).
           !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> ((m:num) * (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num))) [39]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "B1:num") (X_CHOOSE_TAC (parse_term "N1:num")))),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA5))),2,39;
|miz}));;

let NADD_MUL_LINV_LEMMA7 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  ("@binding:realax.ml:1097:4:NADD_MUL_LINV_LEMMA7:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(B:num) (N:num).
             !(m:num) (n:num).
                 (N:num) <= (m:num) /\ (N:num) <= (n:num)
                 ==> (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (B:num) * ((m:num) + (n:num))) [1]
proof
  let x be nadd;
  !(N:num) (B:num).
      (!(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> ((m:num) * (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)))
      ==> (?(B':num) (N':num).
               !(m:num) (n:num).
                   (N':num) <= (m:num) /\ (N':num) <= (n:num)
                   ==> (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       (B':num) * ((m:num) + (n:num))) [2]
  proof
    let N B be num;
    assume !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> ((m:num) * (n:num)) *
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)) [3];
    !(m:num) (n:num).
        (N:num) + 1 <= (m:num) /\ (N:num) + 1 <= (n:num)
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [4]
    proof
      let m n be num;
      (N:num) + 1 <= (n:num)
      ==> (N:num) + 1 <= (m:num)
      ==> (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          (B:num) * ((m:num) + (n:num)) [5]
      proof
        assume (N:num) + 1 <= (n:num) [6];
        assume (N:num) + 1 <= (m:num) [7];
        (N:num) <= (N:num) + 1 /\ (N:num) + 1 <= (m:num) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_ADD]),3,7,6;
        ?(n:num). (N:num) <= (n:num) /\ (n:num) <= (m:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),3,7,6,8;
        (N:num) <= (m:num) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,7,6,9;
        (N:num) <= (N:num) + 1 /\ (N:num) + 1 <= (n:num) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_ADD]),3,7,6;
        ?(n':num). (N:num) <= (n':num) /\ (n':num) <= (n:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),3,7,6,11;
        (N:num) <= (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,7,6,12;
        (N:num) <= (m:num) /\ (N:num) <= (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,7,6,10,13;
        1 <= (N:num) + 1 /\ (N:num) + 1 <= (m:num) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_ADDR]),3,7,6;
        ?(n:num). 1 <= (n:num) /\ (n:num) <= (m:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),3,7,6,15;
        1 <= (m:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,7,6,16;
        1 <= (N:num) + 1 /\ (N:num) + 1 <= (n:num) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_ADDR]),3,7,6;
        ?(n':num). 1 <= (n':num) /\ (n':num) <= (n:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),3,7,6,18;
        1 <= (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,7,6,19;
        1 <= (m:num) /\ 1 <= (n:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,7,6,17,20;
        1 * 1 <= (m:num) * (n:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),3,7,6,21;
        (SUC:num->num) 0 <= (m:num) * (n:num) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQT_ELIM (REWRITE_CONV [ARITH] (parse_term "SUC 0 = 1 * 1"))]),3,7,6,22;
        ~((m:num) * (n:num) <= 0) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_LE; GSYM LE_SUC_LT]),3,7,6,23;
        ~((m:num) * (n:num) = 0) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM (CONJUNCT1 LE)]),3,7,6,24;
        ~((dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          (B:num) * ((m:num) + (n:num)))
        ==> ~((m:num) * (n:num) = 0) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),3,7,6,25;
        (m:num) * (n:num) = 0
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),3,7,6,26;
        (m:num) * (n:num) = 0 \/
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * ((m:num) + (n:num))
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC)),3,7,6,27;
        ((m:num) * (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        ((m:num) * (n:num)) * (B:num) * ((m:num) + (n:num))
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),3,7,6,28;
        ((m:num) * (n:num)) *
        (dist:num#num->num)
        ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
         (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
        (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num))
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [AC MULT_AC (parse_term "a * b * c = b * a * c")]),3,7,6,29;
        (N:num) <= (m:num) /\ (N:num) <= (n:num)
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),3,7,6,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "N <= m /\\ N <= n") MP_TAC),3,7,6,14,31;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "B:num"; parse_term "N + 1"]),3,4;
  (?(B:num) (N:num).
       !(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> ((m:num) * (n:num)) *
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) * (n:num)) * ((m:num) + (n:num)))
  ==> (?(B:num) (N:num).
           !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B:num) * ((m:num) + (n:num))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "B:num") (X_CHOOSE_TAC (parse_term "N:num")))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA6))),32;
|miz}));;

let NADD_MUL_LINV_LEMMA7a = Miz3_inline.prove
 (`!x. ~(x === &0) ==> !N. ?A B. !m n. m <= N ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= A * n + B`,
  ("@binding:realax.ml:1119:4:NADD_MUL_LINV_LEMMA7a:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (!(N:num).
             ?(A:num) (B:num).
                 !(m:num) (n:num).
                     (m:num) <= (N:num)
                     ==> (dist:num#num->num)
                         ((m:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                          (n:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                         (A:num) * (n:num) + (B:num)) [1]
proof
  let x be nadd;
  !(A0:num) (B0:num).
      (!(n:num).
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
           (A0:num) * (n:num) + (B0:num))
      ==> (!(N:num).
               ?(A:num) (B:num).
                   !(m:num) (n:num).
                       (m:num) <= (N:num)
                       ==> (dist:num#num->num)
                           ((m:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                            (n:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                           (A:num) * (n:num) + (B:num)) [2]
  proof
    let A0 B0 be num;
    assume !(n:num).
               (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
               (A0:num) * (n:num) + (B0:num) [3];
    !(m:num) (n:num).
        (m:num) <= 0
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (nadd_rinv:nadd->num->num) (x:nadd) 0 * (n:num) + 0 [4]
    proof
      let m n be num;
      (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) 0 <=
      (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) 0 [5]
        by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC LE_REFL),3;
      (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) 0 <=
      (nadd_rinv:nadd->num->num) (x:nadd) 0 * (n:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),3,5;
      (dist:num#num->num)
      (0 * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
       (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) 0) <=
      (nadd_rinv:nadd->num->num) (x:nadd) 0 * (n:num) + 0 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_CLAUSES; DIST_LZERO; ADD_CLAUSES]),3,6;
      (m:num) = 0
      ==> (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          (nadd_rinv:nadd->num->num) (x:nadd) 0 * (n:num) + 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),3,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE]),3,8;
    ?(A:num) (B:num).
        !(m:num) (n:num).
            (m:num) <= 0
            ==> (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                (A:num) * (n:num) + (B:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "nadd_rinv x 0"; parse_term "0"]),3,4;
    !(N:num).
        (?(A:num) (B:num).
             !(m:num) (n:num).
                 (m:num) <= (N:num)
                 ==> (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (A:num) * (n:num) + (B:num))
        ==> (?(A:num) (B:num).
                 !(m:num) (n:num).
                     (m:num) <= (SUC:num->num) (N:num)
                     ==> (dist:num#num->num)
                         ((m:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                          (n:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                         (A:num) * (n:num) + (B:num)) [10]
    proof
      let N be num;
      assume ?(A:num) (B:num).
                 !(m:num) (n:num).
                     (m:num) <= (N:num)
                     ==> (dist:num#num->num)
                         ((m:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                          (n:num) *
                          (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                         (A:num) * (n:num) + (B:num) [11];
      !(A:num) (B:num).
          (!(m:num) (n:num).
               (m:num) <= (N:num)
               ==> (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (A:num) * (n:num) + (B:num))
          ==> (?(A':num) (B':num).
                   !(m:num) (n:num).
                       (m:num) <= (SUC:num->num) (N:num)
                       ==> (dist:num#num->num)
                           ((m:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                            (n:num) *
                            (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                           (A':num) * (n:num) + (B':num)) [12]
      proof
        let A B be num;
        assume !(m:num) (n:num).
                   (m:num) <= (N:num)
                   ==> (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       (A:num) * (n:num) + (B:num) [13];
        !(m:num) (n:num).
            (m:num) <= (SUC:num->num) (N:num)
            ==> (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                ((A:num) +
                 (nadd_rinv:nadd->num->num) (x:nadd)
                 ((SUC:num->num) (N:num)) +
                 (SUC:num->num) (N:num) * (A0:num)) *
                (n:num) +
                (SUC:num->num) (N:num) * (B0:num) +
                (B:num) [14]
        proof
          let m n be num;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          (SUC:num->num) (N:num) * ((A0:num) * (n:num) + (B0:num)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3,11,13;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          ((SUC:num->num) (N:num) * (A0:num)) * (n:num) +
          (SUC:num->num) (N:num) * (B0:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_ASSOC; GSYM LEFT_ADD_DISTRIB]),3,11,13,15;
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
          (n:num) <=
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
          (n:num) +
          (A:num) * (n:num) +
          (B:num) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MATCH_ACCEPT_TAC LE_ADD),3,11,13;
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
          (n:num) +
          (A:num) * (n:num) +
          (B:num) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [MULT_SYM]),3,11,13,17;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
          ((SUC:num->num) (N:num) * (A0:num)) * (n:num) +
          (SUC:num->num) (N:num) * (B0:num) /\
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
          (n:num) +
          (A:num) * (n:num) +
          (B:num) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,11,13,16,18;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) +
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          (((SUC:num->num) (N:num) * (A0:num)) * (n:num) +
           (SUC:num->num) (N:num) * (B0:num)) +
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
          (n:num) +
          (A:num) * (n:num) +
          (B:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),3,11,13,19;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) +
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          ((A:num) * (n:num) +
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) *
           (n:num) +
           ((SUC:num->num) (N:num) * (A0:num)) * (n:num)) +
          (SUC:num->num) (N:num) * (B0:num) +
          (B:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC (parse_term "(a + b + c) + d + e = (c + d) + (b + a + e)")]),3,11,13,20;
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) +
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          ((A:num) +
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) +
           (SUC:num->num) (N:num) * (A0:num)) *
          (n:num) +
          (SUC:num->num) (N:num) * (B0:num) +
          (B:num) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),3,11,13,21;
          (dist:num#num->num)
          ((SUC:num->num) (N:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num))) <=
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) +
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) /\
          (SUC:num->num) (N:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) (n:num) +
          (n:num) *
          (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) <=
          ((A:num) +
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) +
           (SUC:num->num) (N:num) * (A0:num)) *
          (n:num) +
          (SUC:num->num) (N:num) * (B0:num) +
          (B:num) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DIST_ADDBOUND]),3,11,13,22;
          ?(n':num).
              (dist:num#num->num)
              ((SUC:num->num) (N:num) *
               (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) *
               (nadd_rinv:nadd->num->num) (x:nadd)
               ((SUC:num->num) (N:num))) <=
              (n':num) /\
              (n':num) <=
              ((A:num) +
               (nadd_rinv:nadd->num->num) (x:nadd)
               ((SUC:num->num) (N:num)) +
               (SUC:num->num) (N:num) * (A0:num)) *
              (n:num) +
              (SUC:num->num) (N:num) * (B0:num) +
              (B:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N)")),3,11,13,23;
          (dist:num#num->num)
          ((SUC:num->num) (N:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num))) <=
          ((A:num) +
           (nadd_rinv:nadd->num->num) (x:nadd) ((SUC:num->num) (N:num)) +
           (SUC:num->num) (N:num) * (A0:num)) *
          (n:num) +
          (SUC:num->num) (N:num) * (B0:num) +
          (B:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,11,13,24;
          (m:num) <= (N:num)
          ==> (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) +
               (nadd_rinv:nadd->num->num) (x:nadd)
               ((SUC:num->num) (N:num)) +
               (SUC:num->num) (N:num) * (A0:num)) *
              (n:num) +
              (SUC:num->num) (N:num) * (B0:num) +
              (B:num) [26]
          proof
            assume (m:num) <= (N:num) [27];
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (A:num) * (n:num) + (B:num) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,11,13,27,27;
            (A:num) * (n:num) <=
            (((A:num) +
              (nadd_rinv:nadd->num->num) (x:nadd)
              ((SUC:num->num) (N:num))) +
             (SUC:num->num) (N:num) * (A0:num)) *
            (n:num) +
            (SUC:num->num) (N:num) * (B0:num) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]),3,11,13,27;
            (A:num) * (n:num) + (B:num) <=
            ((A:num) +
             (nadd_rinv:nadd->num->num) (x:nadd)
             ((SUC:num->num) (N:num)) +
             (SUC:num->num) (N:num) * (A0:num)) *
            (n:num) +
            (SUC:num->num) (N:num) * (B0:num) +
            (B:num) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL]),3,11,13,27,29;
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (A:num) * (n:num) + (B:num) /\
            (A:num) * (n:num) + (B:num) <=
            ((A:num) +
             (nadd_rinv:nadd->num->num) (x:nadd)
             ((SUC:num->num) (N:num)) +
             (SUC:num->num) (N:num) * (A0:num)) *
            (n:num) +
            (SUC:num->num) (N:num) * (B0:num) +
            (B:num) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,11,13,27,28,30;
            ?(n':num).
                (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                (n':num) /\
                (n':num) <=
                ((A:num) +
                 (nadd_rinv:nadd->num->num) (x:nadd)
                 ((SUC:num->num) (N:num)) +
                 (SUC:num->num) (N:num) * (A0:num)) *
                (n:num) +
                (SUC:num->num) (N:num) * (B0:num) +
                (B:num) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A * n + B")),3,11,13,27,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,11,13,27,32;
          (m:num) = (SUC:num->num) (N:num) \/ (m:num) <= (N:num)
          ==> (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) +
               (nadd_rinv:nadd->num->num) (x:nadd)
               ((SUC:num->num) (N:num)) +
               (SUC:num->num) (N:num) * (A0:num)) *
              (n:num) +
              (SUC:num->num) (N:num) * (B0:num) +
              (B:num) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)),3,11,13,25,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE]),3,11,13,33;
        ?(B:num).
            !(m:num) (n:num).
                (m:num) <= (SUC:num->num) (N:num)
                ==> (dist:num#num->num)
                    ((m:num) *
                     (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                     (n:num) *
                     (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                    ((A:num) +
                     (nadd_rinv:nadd->num->num) (x:nadd)
                     ((SUC:num->num) (N:num)) +
                     (SUC:num->num) (N:num) * (A0:num)) *
                    (n:num) +
                    (B:num) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC N * B0 + B")),3,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "A + (nadd_rinv(x)(SUC N) + SUC N * A0)")),3,11,13,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  (X_CHOOSE_THEN (parse_term "A:num") (X_CHOOSE_TAC (parse_term "B:num")))),3,11,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,9,10;
  (?(A:num) (B:num).
       !(n:num).
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num) <=
           (A:num) * (n:num) + (B:num))
  ==> (!(N:num).
           ?(A:num) (B:num).
               !(m:num) (n:num).
                   (m:num) <= (N:num)
                   ==> (dist:num#num->num)
                       ((m:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                        (n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                       (A:num) * (n:num) + (B:num)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A0:num") (X_CHOOSE_TAC (parse_term "B0:num")))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA0))),35;
|miz}));;

let NADD_MUL_LINV_LEMMA8 = Miz3_inline.prove
 (`!x. ~(x === &0) ==>
        ?B. !m n. dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  ("@binding:realax.ml:1149:4:NADD_MUL_LINV_LEMMA8:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (?(B:num).
             !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                 (B:num) * ((m:num) + (n:num))) [1]
proof
  let x be nadd;
  assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2];
  !(N:num) (B0:num).
      (!(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B0:num) * ((m:num) + (n:num)))
      ==> (?(B:num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B:num) * ((m:num) + (n:num))) [3]
  proof
    let N B0 be num;
    assume !(m:num) (n:num).
               (N:num) <= (m:num) /\ (N:num) <= (n:num)
               ==> (dist:num#num->num)
                   ((m:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                    (n:num) *
                    (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                   (B0:num) * ((m:num) + (n:num)) [4];
    !(A:num) (B:num).
        (!(m:num) (n:num).
             (m:num) <= (N:num)
             ==> (dist:num#num->num)
                 ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                 (A:num) * (n:num) + (B:num))
        ==> (?(B':num).
                 !(m:num) (n:num).
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (B':num) * ((m:num) + (n:num))) [5]
    proof
      let A B be num;
      assume !(m:num) (n:num).
                 (m:num) <= (N:num)
                 ==> (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (A:num) * (n:num) + (B:num) [6];
      !(m:num) (n:num).
          (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [7]
      proof
        let m n be num;
        (N:num) <= (m:num)
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [8]
        proof
          assume (N:num) <= (m:num) [9];
          (N:num) <= (n:num)
          ==> (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [10]
          proof
            assume (N:num) <= (n:num) [11];
            (N:num) <= (m:num) /\ (N:num) <= (n:num) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,6,9,11;
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B0:num) * ((m:num) + (n:num)) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,9,11,12;
            (B0:num) * ((m:num) + (n:num)) <=
            ((B0:num) + (A:num)) * ((m:num) + (n:num)) + (B:num) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]),2,4,6,9,11;
            (B0:num) * ((m:num) + (n:num)) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV (funpow 2 LAND_CONV)) [ADD_SYM]),2,4,6,9,11,14;
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B0:num) * ((m:num) + (n:num)) /\
            (B0:num) * ((m:num) + (n:num)) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,6,9,11,13,15;
            ?(n':num).
                (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                (n':num) /\
                (n':num) <=
                ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "B0 * (m + n)")),2,4,6,9,11,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,11,17;
          (!(n':num).
               (dist:num#num->num)
               ((n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n':num),
                (n':num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num)) <=
               (A:num) * (n':num) + (B:num))
          ==> (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [18]
          proof
            assume !(n':num).
                       (dist:num#num->num)
                       ((n:num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n':num),
                        (n':num) *
                        (nadd_rinv:nadd->num->num) (x:nadd) (n:num)) <=
                       (A:num) * (n':num) + (B:num) [19];
            (A:num) * (m:num) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]),2,4,6,9,19;
            (dist:num#num->num)
            ((n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num),
             (m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num)) <=
            (A:num) * (m:num) + (B:num) /\
            (A:num) * (m:num) + (B:num) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_ADD_RCANCEL]),2,4,6,9,19,20;
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (A:num) * (m:num) + (B:num) /\
            (A:num) * (m:num) + (B:num) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),2,4,6,9,19,21;
            ?(n':num).
                (dist:num#num->num)
                ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                (n':num) /\
                (n':num) <=
                ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A * m + B")),2,4,6,9,19,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,9,19,23;
          (n:num) <= (N:num)
          ==> (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),2,4,6,9,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC
  (SPECL [parse_term "N:num"; parse_term "n:num"] LE_CASES)),2,4,6,9,10,24;
        (!(n':num).
             (dist:num#num->num)
             ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n':num),
              (n':num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
             (A:num) * (n':num) + (B:num))
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [25]
        proof
          assume !(n:num).
                     (dist:num#num->num)
                     ((m:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                     (A:num) * (n:num) + (B:num) [26];
          (A:num) * (n:num) <=
          ((A:num) + (B0:num)) * ((n:num) + (m:num)) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]),2,4,6,26;
          (A:num) * (n:num) <=
          ((A:num) + (B0:num)) * ((m:num) + (n:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [ADD_SYM]),2,4,6,26,27;
          (dist:num#num->num)
          ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
          (A:num) * (n:num) + (B:num) /\
          (A:num) * (n:num) + (B:num) <=
          ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_ADD_RCANCEL]),2,4,6,26,28;
          ?(n':num).
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              (n':num) /\
              (n':num) <=
              ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A * n + B")),2,4,6,26,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,26,30;
        (m:num) <= (N:num)
        ==> (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),2,4,6,25;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC
  (SPECL [parse_term "N:num"; parse_term "m:num"] LE_CASES)),2,4,6,8,31;
      ?(B:num).
          !(m:num) (n:num).
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              ((A:num) + (B0:num)) * ((m:num) + (n:num)) + (B:num) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "B:num")),2,4,6,7;
      ?(A:num) (B:num).
          !(m:num) (n:num).
              (dist:num#num->num)
              ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
              (A:num) * ((m:num) + (n:num)) + (B:num) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "A + B0")),2,4,6,32;
      ?(A:num) (B:num).
          (dist:num#num->num)
          (0 * (nadd_rinv:nadd->num->num) (x:nadd) 0,
           0 * (nadd_rinv:nadd->num->num) (x:nadd) 0) =
          0 /\
          (!(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (A:num) * ((m:num) + (n:num)) + (B:num)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DIST_REFL]),2,4,6,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC BOUNDS_NOTZERO),2,4,6,34;
    (?(A:num) (B:num).
         !(m:num) (n:num).
             (m:num) <= (N:num)
             ==> (dist:num#num->num)
                 ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                 (A:num) * (n:num) + (B:num))
    ==> (?(B:num).
             !(m:num) (n:num).
                 (dist:num#num->num)
                 ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
                 (B:num) * ((m:num) + (n:num))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A:num") (X_CHOOSE_TAC (parse_term "B:num")))),2,4,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "N:num")))
     (MATCH_MP NADD_MUL_LINV_LEMMA7a))),2,4,35;
  (?(B:num) (N:num).
       !(m:num) (n:num).
           (N:num) <= (m:num) /\ (N:num) <= (n:num)
           ==> (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num)))
  ==> (?(B:num).
           !(m:num) (n:num).
               (dist:num#num->num)
               ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
               (B:num) * ((m:num) + (n:num))) [36]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "B0:num") (X_CHOOSE_TAC (parse_term "N:num")))),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA7))),2,36;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the multiplicative inverse proper.                                    *)
(* ------------------------------------------------------------------------- *)

let nadd_inv = new_definition
  `nadd_inv(x) = if x === &0 then &0 else afn(nadd_rinv x)`;;

override_interface ("inv",`nadd_inv:nadd->nadd`);;

let NADD_INV = Miz3_inline.prove
 (`!x. fn(nadd_inv x) = if x === &0 then (\n. 0) else nadd_rinv x`,
  ("@binding:realax.ml:1188:4:NADD_INV:0", {miz|!(x:nadd).
    (dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd)) =
    (if (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
     then \(n:num). 0
     else (nadd_rinv:nadd->num->num) (x:nadd)) [1]
proof
  let x be nadd;
  (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
  ==> (dest_nadd:nadd->num->num)
      (if (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0)
       then (nadd_of_num:num->nadd) 0
       else (mk_nadd:(num->num)->nadd)
            ((nadd_rinv:nadd->num->num) (x:nadd))) =
      (if (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0)
       then \(n:num). 0
       else (nadd_rinv:nadd->num->num) (x:nadd)) [2]
  proof
    assume (nadd_eq:nadd->nadd->bool) (x:nadd)
           ((nadd_of_num:num->nadd) 0) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NADD_OF_NUM; MULT_CLAUSES]),3;
  ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
  ==> (dest_nadd:nadd->num->num)
      (if (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0)
       then (nadd_of_num:num->nadd) 0
       else (mk_nadd:(num->num)->nadd)
            ((nadd_rinv:nadd->num->num) (x:nadd))) =
      (if (nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0)
       then \(n:num). 0
       else (nadd_rinv:nadd->num->num) (x:nadd)) [4]
  proof
    assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
            ((nadd_of_num:num->nadd) 0) [5];
    ?(B:num).
        !(m:num) (n:num).
            (dist:num#num->num)
            ((m:num) * (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (nadd_rinv:nadd->num->num) (x:nadd) (m:num)) <=
            (B:num) * ((m:num) + (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NADD_MUL_LINV_LEMMA8),5,5;
    (dest_nadd:nadd->num->num)
    ((mk_nadd:(num->num)->nadd) ((nadd_rinv:nadd->num->num) (x:nadd))) =
    (nadd_rinv:nadd->num->num) (x:nadd) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM nadd_rep; is_nadd]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NADD_OF_NUM; MULT_CLAUSES]),5,7;
  (dest_nadd:nadd->num->num)
  (if (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
   then (nadd_of_num:num->nadd) 0
   else (mk_nadd:(num->num)->nadd)
        ((nadd_rinv:nadd->num->num) (x:nadd))) =
  (if (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
   then \(n:num). 0
   else (nadd_rinv:nadd->num->num) (x:nadd)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC
  (parse_term
     "(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nadd_inv]),8;
|miz}));;

let NADD_MUL_LINV = Miz3_inline.prove
 (`!x. ~(x === &0) ==> inv(x) ** x === &1`,
  ("@binding:realax.ml:1195:4:NADD_MUL_LINV:0", {miz|!(x:nadd).
    ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (nadd_eq:nadd->nadd->bool)
        ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (x:nadd))
        (x:nadd))
        ((nadd_of_num:num->nadd) 1) [1]
proof
  let x be nadd;
  assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
          ((nadd_of_num:num->nadd) 0) [2];
  !(A1:num) (B1:num).
      (!(n:num).
           (dist:num#num->num)
           ((n:num) *
            (dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd))
            ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
            (dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd))
            (n:num) *
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
           (A1:num) * (n:num) + (B1:num))
      ==> (?(A:num) (B:num).
               !(n:num).
                   (n:num) *
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num)
                    ((nadd_inv:nadd->nadd) (x:nadd))
                    ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                    (dest_nadd:nadd->num->num)
                    ((nadd_of_num:num->nadd) 1)
                    (n:num)) <=
                   (A:num) * (n:num) + (B:num)) [3]
  proof
    let A1 B1 be num;
    assume !(n:num).
               (dist:num#num->num)
               ((n:num) *
                (dest_nadd:nadd->num->num)
                ((nadd_inv:nadd->nadd) (x:nadd))
                ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                (dest_nadd:nadd->num->num)
                ((nadd_inv:nadd->nadd) (x:nadd))
                (n:num) *
                (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
               (A1:num) * (n:num) + (B1:num) [4];
    !(N:num).
        (!(n:num).
             (N:num) <= (n:num)
             ==> (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                  (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (n:num)) <=
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num))
        ==> (?(A:num) (B:num).
                 !(n:num).
                     (dist:num#num->num)
                     ((n:num) *
                      (dest_nadd:nadd->num->num)
                      ((nadd_inv:nadd->nadd) (x:nadd))
                      ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                      (n:num) * (n:num)) <=
                     (A:num) * (n:num) + (B:num)) [5]
    proof
      let N be num;
      assume !(n:num).
                 (N:num) <= (n:num)
                 ==> (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) * (n:num)) <=
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num) [6];
      !(A':num) (B':num).
          (!(n:num).
               (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
               (A':num) * (n:num) + (B':num))
          ==> (?(A:num) (B:num).
                   !(n:num).
                       (dist:num#num->num)
                       ((n:num) *
                        (dest_nadd:nadd->num->num)
                        ((nadd_inv:nadd->nadd) (x:nadd))
                        ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                        (n:num) * (n:num)) <=
                       (A:num) * (n:num) + (B:num)) [7]
      proof
        let A' B' be num;
        assume !(n:num).
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (A':num) * (n:num) + (B':num) [8];
        !(n:num).
            (N:num) <= (n:num)
            ==> (dist:num#num->num)
                ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                 (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (n:num)) <=
                (A':num) * (n:num) + (B':num) [9]
        proof
          let n be num;
          assume (N:num) <= (n:num) [10];
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (n:num)) <=
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,8,10,10;
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
           (n:num) * (n:num)) <=
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) /\
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
          (A':num) * (n:num) + (B':num) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,6,8,10,11;
          ?(n':num).
              (dist:num#num->num)
              ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
               (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
               (n:num) * (n:num)) <=
              (n':num) /\
              (n':num) <= (A':num) * (n:num) + (B':num) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(dest_nadd:nadd->num->num) (x:nadd) (n:num)")),2,4,6,8,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,8,10,13;
        ?(B2:num) (N:num).
            !(n:num).
                (N:num) <= (n:num)
                ==> (dist:num#num->num)
                    ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                     (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                     (n:num) * (n:num)) <=
                    (A':num) * (n:num) + (B2:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "B':num"; parse_term "N:num"]),2,4,6,8,9;
        ?(B2:num).
            !(n:num).
                (dist:num#num->num)
                ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                 (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (n:num)) <=
                (A':num) * (n:num) + (B2:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [BOUNDS_IGNORE]),2,4,6,8,14;
        ?(A2:num) (B2:num).
            !(n:num).
                (dist:num#num->num)
                ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                 (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                 (n:num) * (n:num)) <=
                (A2:num) * (n:num) + (B2:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A':num")),2,4,6,8,15;
        !(A2:num) (B2:num).
            (!(n:num).
                 (dist:num#num->num)
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                  (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                  (n:num) * (n:num)) <=
                 (A2:num) * (n:num) + (B2:num))
            ==> (?(A:num) (B:num).
                     !(n:num).
                         (dist:num#num->num)
                         ((n:num) *
                          (dest_nadd:nadd->num->num)
                          ((nadd_inv:nadd->nadd) (x:nadd))
                          ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                          (n:num) * (n:num)) <=
                         (A:num) * (n:num) + (B:num)) [17]
        proof
          let A2 B2 be num;
          assume !(n:num).
                     (dist:num#num->num)
                     ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                      (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                      (n:num) * (n:num)) <=
                     (A2:num) * (n:num) + (B2:num) [18];
          !(n:num).
              (dist:num#num->num)
              ((n:num) *
               (dest_nadd:nadd->num->num)
               ((nadd_inv:nadd->nadd) (x:nadd))
               ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
               (n:num) * (n:num)) <=
              ((A1:num) + (A2:num)) * (n:num) + (B1:num) + (B2:num) [19]
          proof
            let n be num;
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num),
             (n:num) * (n:num)) <=
            (A2:num) * (n:num) + (B2:num) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [NADD_INV]),2,4,6,8,18;
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            (A2:num) * (n:num) + (B2:num) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [MULT_SYM]),2,4,6,8,18,20;
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
            (A1:num) * (n:num) + (B1:num) /\
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            (A2:num) * (n:num) + (B2:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,6,8,18,21;
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) +
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            ((A1:num) * (n:num) + (B1:num)) +
            (A2:num) * (n:num) +
            (B2:num) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_ADD2),2,4,6,8,18,22;
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) +
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            ((A1:num) * (n:num) + (A2:num) * (n:num)) +
            (B1:num) +
            (B2:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC (parse_term "(a + b) + c + d = (a + c) + (b + d)")]),2,4,6,8,18,23;
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num)) +
            (dist:num#num->num)
            ((dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             (n:num) *
             (dest_nadd:nadd->num->num) (x:nadd) (n:num),
             (n:num) * (n:num)) <=
            ((A1:num) + (A2:num)) * (n:num) + (B1:num) + (B2:num) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),2,4,6,8,18,24;
            ?(n':num).
                (dist:num#num->num)
                ((n:num) *
                 (dest_nadd:nadd->num->num)
                 ((nadd_inv:nadd->nadd) (x:nadd))
                 ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
                 (n':num)) +
                (dist:num#num->num) ((n':num),(n:num) * (n:num)) <=
                ((A1:num) + (A2:num)) * (n:num) + (B1:num) + (B2:num) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd)) (n:num) *\n(dest_nadd:nadd->num->num) (x:nadd) (n:num)")),2,4,6,8,18,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIST_TRIANGLE_LE),2,4,6,8,18,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A1 + A2"; parse_term "B1 + B2"]),2,4,6,8,18,19;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?(A2:num) (B2:num).\n    !(n:num).\n        (dist:num#num->num)\n        ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *\n         (nadd_rinv:nadd->num->num) (x:nadd) (n:num),\n         (n:num) * (n:num)) <=\n        (A2:num) * (n:num) + (B2:num)")
  STRIP_ASSUME_TAC),2,4,6,8,16,17;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_CHOOSE_THEN (parse_term "A':num") (X_CHOOSE_TAC (parse_term "B':num"))
  (SPEC (parse_term "x:nadd") NADD_BOUND)),2,4,6,7;
    ?(A:num) (B:num).
        !(n:num).
            (dist:num#num->num)
            ((n:num) *
             (dest_nadd:nadd->num->num)
             ((nadd_inv:nadd->nadd) (x:nadd))
             ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
             (n:num) * (n:num)) <=
            (A:num) * (n:num) + (B:num) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "N:num")) (MATCH_MP NADD_MUL_LINV_LEMMA2))),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIST_LMUL; NADD_OF_NUM; MULT_CLAUSES]),2,4,27;
  ?(A:num) (B:num).
      !(n:num).
          (n:num) *
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd))
           ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
           (dest_nadd:nadd->num->num) ((nadd_of_num:num->nadd) 1)
           (n:num)) <=
          (A:num) * (n:num) + (B:num) [28] by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_THEN (parse_term "A1:num") (X_CHOOSE_TAC (parse_term "B1:num"))
  (SPECL [parse_term "(nadd_inv:nadd->nadd) (x:nadd)"; parse_term "x:nadd"]
     NADD_ALTMUL)),2,3;
  ?(B:num).
      !(n:num).
          (dist:num#num->num)
          ((dest_nadd:nadd->num->num) ((nadd_inv:nadd->nadd) (x:nadd))
           ((dest_nadd:nadd->num->num) (x:nadd) (n:num)),
           (dest_nadd:nadd->num->num) ((nadd_of_num:num->nadd) 1)
           (n:num)) <=
          (B:num) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [BOUNDS_DIVIDED]),2,28;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nadd_eq; NADD_MUL]),2,29;
|miz}));;

let NADD_INV_0 = Miz3_inline.prove
 (`inv(&0) === &0`,
  ("@binding:realax.ml:1220:4:NADD_INV_0:0", {miz|(nadd_eq:nadd->nadd->bool)
((nadd_inv:nadd->nadd) ((nadd_of_num:num->nadd) 0))
((nadd_of_num:num->nadd) 0) [1] by REWRITE_TAC [nadd_inv; NADD_EQ_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Welldefinedness follows from already established principles because if    *)
(* x = y then y' = y' 1 = y' (x' x) = y' (x' y) = (y' y) x' = 1 x' = x'      *)
(* ------------------------------------------------------------------------- *)

let NADD_INV_WELLDEF = Miz3_inline.prove
 (`!x y. x === y ==> inv(x) === inv(y)`,
  ("@binding:realax.ml:1229:4:NADD_INV_WELLDEF:0", {miz|!(x:nadd) (y:nadd).
    (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd)
    ==> (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
        ((nadd_inv:nadd->nadd) (y:nadd)) [1]
proof
  let x y be nadd;
  assume (nadd_eq:nadd->nadd->bool) (x:nadd) (y:nadd) [2];
  (nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
  ==> (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_inv:nadd->nadd) (y:nadd)) [3]
  proof
    assume (nadd_eq:nadd->nadd->bool) (x:nadd)
           ((nadd_of_num:num->nadd) 0) [4];
    (nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NADD_EQ_TRANS; NADD_EQ_SYM]),2,4;
    (nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
        ((nadd_inv:nadd->nadd) (y:nadd)) [6]
    proof
      assume (nadd_eq:nadd->nadd->bool) (y:nadd)
             ((nadd_of_num:num->nadd) 0) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [nadd_inv; NADD_EQ_REFL]),2,4,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0)")
  ASSUME_TAC),2,4,5,6;
  ~(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)
  ==> (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_inv:nadd->nadd) (y:nadd)) [8]
  proof
    assume ~(nadd_eq:nadd->nadd->bool) (x:nadd)
            ((nadd_of_num:num->nadd) 0) [9];
    ~(nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NADD_EQ_TRANS; NADD_EQ_SYM]),2,9;
    ~(nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0)
    ==> (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
        ((nadd_inv:nadd->nadd) (y:nadd)) [11]
    proof
      assume ~(nadd_eq:nadd->nadd->bool) (y:nadd)
              ((nadd_of_num:num->nadd) 0) [12];
      (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd)
       ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))
       (y:nadd))
      ((nadd_inv:nadd->nadd) (x:nadd))) [13] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [NADD_MUL_LINV;
  NADD_MUL_WELLDEF;
  NADD_EQ_REFL;
  NADD_MUL_LID;
  NADD_EQ_TRANS;
  NADD_EQ_SYM]),2,9,12;
      (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (x:nadd))
      (y:nadd))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let TAC tm ths =\n  thenl_\n    (then_ (then_ (MATCH_MP_TAC NADD_EQ_TRANS) (EXISTS_TAC tm)) CONJ_TAC)\n    [ALL_TAC; ASM_MESON_TAC ths] in\nTAC\n  (parse_term\n     \"(nadd_mul:nadd->nadd->nadd)\\n((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd)) (y:nadd))\\n((nadd_inv:nadd->nadd) (x:nadd))\")\n  [NADD_MUL_ASSOC;\n  NADD_MUL_SYM;\n  NADD_EQ_TRANS;\n  NADD_MUL_WELLDEF;\n  NADD_EQ_REFL]"),2,9,12,13;
      (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))
      ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (x:nadd))
      (x:nadd))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let TAC tm ths =\n  thenl_\n    (then_ (then_ (MATCH_MP_TAC NADD_EQ_TRANS) (EXISTS_TAC tm)) CONJ_TAC)\n    [ALL_TAC; ASM_MESON_TAC ths] in\nTAC\n  (parse_term\n     \"(nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))\\n((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (x:nadd)) (y:nadd))\")\n  [NADD_MUL_WELLDEF; NADD_EQ_REFL; NADD_EQ_SYM]"),2,9,12,14;
      (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))
      ((nadd_of_num:num->nadd) 1)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let TAC tm ths =\n  thenl_\n    (then_ (then_ (MATCH_MP_TAC NADD_EQ_TRANS) (EXISTS_TAC tm)) CONJ_TAC)\n    [ALL_TAC; ASM_MESON_TAC ths] in\nTAC\n  (parse_term\n     \"(nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))\\n((nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (x:nadd)) (x:nadd))\")\n  [NADD_MUL_LINV; NADD_MUL_WELLDEF; NADD_EQ_REFL]"),2,9,12,15;
      (nadd_eq:nadd->nadd->bool) ((nadd_inv:nadd->nadd) (x:nadd))
      ((nadd_inv:nadd->nadd) (y:nadd)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let TAC tm ths =\n  thenl_\n    (then_ (then_ (MATCH_MP_TAC NADD_EQ_TRANS) (EXISTS_TAC tm)) CONJ_TAC)\n    [ALL_TAC; ASM_MESON_TAC ths] in\nTAC\n  (parse_term\n     \"(nadd_mul:nadd->nadd->nadd) ((nadd_inv:nadd->nadd) (y:nadd))\\n((nadd_of_num:num->nadd) 1)\")\n  [NADD_MUL_SYM; NADD_MUL_LID; NADD_EQ_TRANS]"),2,9,12,16;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,9,12,17;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(nadd_eq:nadd->nadd->bool) (y:nadd) ((nadd_of_num:num->nadd) 0)")
  ASSUME_TAC),2,9,10,11;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term
     "(nadd_eq:nadd->nadd->bool) (x:nadd) ((nadd_of_num:num->nadd) 0)")),2,3,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the new type.                                               *)
(* ------------------------------------------------------------------------- *)

let hreal_tybij =
  define_quotient_type "hreal" ("mk_hreal","dest_hreal") `(===)`;;

do_list overload_interface
 ["+",`hreal_add:hreal->hreal->hreal`;
  "*",`hreal_mul:hreal->hreal->hreal`;
  "<=",`hreal_le:hreal->hreal->bool`];;

do_list override_interface
 ["&",`hreal_of_num:num->hreal`;
  "inv",`hreal_inv:hreal->hreal`];;

let hreal_of_num,hreal_of_num_th =
  lift_function (snd hreal_tybij) (NADD_EQ_REFL,NADD_EQ_TRANS)
  "hreal_of_num" NADD_OF_NUM_WELLDEF;;

let hreal_add,hreal_add_th =
  lift_function (snd hreal_tybij) (NADD_EQ_REFL,NADD_EQ_TRANS)
  "hreal_add" NADD_ADD_WELLDEF;;

let hreal_mul,hreal_mul_th =
  lift_function (snd hreal_tybij) (NADD_EQ_REFL,NADD_EQ_TRANS)
  "hreal_mul" NADD_MUL_WELLDEF;;

let hreal_le,hreal_le_th =
  lift_function (snd hreal_tybij) (NADD_EQ_REFL,NADD_EQ_TRANS)
  "hreal_le" NADD_LE_WELLDEF;;

let hreal_inv,hreal_inv_th =
  lift_function (snd hreal_tybij) (NADD_EQ_REFL,NADD_EQ_TRANS)
  "hreal_inv" NADD_INV_WELLDEF;;

let HREAL_COMPLETE =
  (Miz3_inline.theorem "@binding:realax.ml:1289:4:HREAL_COMPLETE:0" {miz|!(P:hreal->bool).
    (?(x:hreal). (P:hreal->bool) (x:hreal)) /\
    (?(M:hreal).
         !(x:hreal).
             (P:hreal->bool) (x:hreal)
             ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal))
    ==> (?(M:hreal).
             (!(x:hreal).
                  (P:hreal->bool) (x:hreal)
                  ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal)) /\
             (!(M':hreal).
                  (!(x:hreal).
                       (P:hreal->bool) (x:hreal)
                       ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                           (M':hreal))
                  ==> (hreal_le:hreal->hreal->bool) (M:hreal)
                      (M':hreal))) [1] by exec_tactic "ACCEPT_TAC (let th1 =\n  ASSUME\n    (parse_term\n       \"(P:nadd->bool) =\\n(\\\\(x:nadd).\\n     (Q:hreal->bool)\\n     ((mk_hreal:(nadd->bool)->hreal) ((nadd_eq:nadd->nadd->bool) (x:nadd))))\") in\nlet th2 = BETA_RULE (AP_THM th1 (parse_term \"x:nadd\")) in\nlet th3 =\n  lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n    [hreal_of_num_th; hreal_add_th; hreal_mul_th; hreal_le_th; th2]\n    (SPEC_ALL NADD_COMPLETE) in\nlet th4 =\n  MATCH_MP (DISCH_ALL th3)\n    (REFL\n       (parse_term\n          \"\\\\(x:nadd).\\n    (Q:hreal->bool)\\n    ((mk_hreal:(nadd->bool)->hreal) ((nadd_eq:nadd->nadd->bool) (x:nadd)))\")) in\nCONV_RULE (GEN_ALPHA_CONV (parse_term \"P:hreal->bool\")) (GEN_ALL th4))";
|miz});;

let [HREAL_OF_NUM_EQ; HREAL_OF_NUM_LE; HREAL_OF_NUM_ADD; HREAL_OF_NUM_MUL;
     HREAL_LE_REFL; HREAL_LE_TRANS; HREAL_LE_ANTISYM; HREAL_LE_TOTAL;
     HREAL_LE_ADD; HREAL_LE_EXISTS; HREAL_ARCH; HREAL_ADD_SYM; HREAL_ADD_ASSOC;
     HREAL_ADD_LID; HREAL_ADD_LCANCEL; HREAL_MUL_SYM; HREAL_MUL_ASSOC;
     HREAL_MUL_LID; HREAL_ADD_LDISTRIB; HREAL_MUL_LINV; HREAL_INV_0] =
  [(Miz3_inline.theorem "@binding:realax.ml:1299:5:HREAL_OF_NUM_EQ:0" {miz|!(m:num) (n:num).
    ((hreal_of_num:num->hreal) (m:num) =
     (hreal_of_num:num->hreal) (n:num)) =
    (m:num) =
    (n:num) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 0)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1299:22:HREAL_OF_NUM_LE:0" {miz|!(m:num) (n:num).
    (hreal_le:hreal->hreal->bool) ((hreal_of_num:num->hreal) (m:num))
    ((hreal_of_num:num->hreal) (n:num)) =
    ((m:num) <= (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 1)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1299:39:HREAL_OF_NUM_ADD:0" {miz|!(m:num) (n:num).
    (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) (m:num))
    ((hreal_of_num:num->hreal) (n:num)) =
    (hreal_of_num:num->hreal) ((m:num) + (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 2)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1299:57:HREAL_OF_NUM_MUL:0" {miz|!(m:num) (n:num).
    (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) (m:num))
    ((hreal_of_num:num->hreal) (n:num)) =
    (hreal_of_num:num->hreal) ((m:num) * (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 3)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1300:5:HREAL_LE_REFL:0" {miz|!(x:hreal). (hreal_le:hreal->hreal->bool) (x:hreal) (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 4)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1300:20:HREAL_LE_TRANS:0" {miz|!(x:hreal) (y:hreal) (z:hreal).
    (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) /\
    (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal)
    ==> (hreal_le:hreal->hreal->bool) (x:hreal) (z:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 5)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1300:36:HREAL_LE_ANTISYM:0" {miz|!(x:hreal) (y:hreal).
    ((hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) /\
     (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)) =
    (x:hreal) =
    (y:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 6)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1300:54:HREAL_LE_TOTAL:0" {miz|!(x:hreal) (y:hreal).
    (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) \/
    (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 7)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1301:5:HREAL_LE_ADD:0" {miz|!(x:hreal) (y:hreal).
    (hreal_le:hreal->hreal->bool) (x:hreal)
    ((hreal_add:hreal->hreal->hreal) (x:hreal) (y:hreal)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 8)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1301:19:HREAL_LE_EXISTS:0" {miz|!(x:hreal) (y:hreal).
    (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal)
    ==> (?(d:hreal).
             (y:hreal) =
             (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 9)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1301:36:HREAL_ARCH:0" {miz|!(x:hreal).
    ?(n:num).
        (hreal_le:hreal->hreal->bool) (x:hreal)
        ((hreal_of_num:num->hreal) (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 10)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1301:48:HREAL_ADD_SYM:0" {miz|!(x:hreal) (y:hreal).
    (hreal_add:hreal->hreal->hreal) (x:hreal) (y:hreal) =
    (hreal_add:hreal->hreal->hreal) (y:hreal) (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 11)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1301:63:HREAL_ADD_ASSOC:0" {miz|!(x:hreal) (y:hreal) (z:hreal).
    (hreal_add:hreal->hreal->hreal) (x:hreal)
    ((hreal_add:hreal->hreal->hreal) (y:hreal) (z:hreal)) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (x:hreal) (y:hreal))
    (z:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 12)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1302:5:HREAL_ADD_LID:0" {miz|!(x:hreal).
    (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
    (x:hreal) =
    (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 13)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1302:20:HREAL_ADD_LCANCEL:0" {miz|!(x:hreal) (y:hreal) (z:hreal).
    (hreal_add:hreal->hreal->hreal) (x:hreal) (y:hreal) =
    (hreal_add:hreal->hreal->hreal) (x:hreal) (z:hreal)
    ==> (y:hreal) = (z:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 14)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1302:39:HREAL_MUL_SYM:0" {miz|!(x:hreal) (y:hreal).
    (hreal_mul:hreal->hreal->hreal) (x:hreal) (y:hreal) =
    (hreal_mul:hreal->hreal->hreal) (y:hreal) (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 15)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1302:54:HREAL_MUL_ASSOC:0" {miz|!(x:hreal) (y:hreal) (z:hreal).
    (hreal_mul:hreal->hreal->hreal) (x:hreal)
    ((hreal_mul:hreal->hreal->hreal) (y:hreal) (z:hreal)) =
    (hreal_mul:hreal->hreal->hreal)
    ((hreal_mul:hreal->hreal->hreal) (x:hreal) (y:hreal))
    (z:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 16)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1303:5:HREAL_MUL_LID:0" {miz|!(x:hreal).
    (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
    (x:hreal) =
    (x:hreal) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 17)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1303:20:HREAL_ADD_LDISTRIB:0" {miz|!(x:hreal) (y:hreal) (z:hreal).
    (hreal_mul:hreal->hreal->hreal) (x:hreal)
    ((hreal_add:hreal->hreal->hreal) (y:hreal) (z:hreal)) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_mul:hreal->hreal->hreal) (x:hreal) (y:hreal))
    ((hreal_mul:hreal->hreal->hreal) (x:hreal) (z:hreal)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 18)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1303:40:HREAL_MUL_LINV:0" {miz|!(x:hreal).
    ~((x:hreal) = (hreal_of_num:num->hreal) 0)
    ==> (hreal_mul:hreal->hreal->hreal)
        ((hreal_inv:hreal->hreal) (x:hreal))
        (x:hreal) =
        (hreal_of_num:num->hreal) 1 [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 19)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1303:56:HREAL_INV_0:0" {miz|(hreal_inv:hreal->hreal) ((hreal_of_num:num->hreal) 0) =
(hreal_of_num:num->hreal) 0 [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem hreal_tybij (NADD_EQ_REFL, NADD_EQ_SYM, NADD_EQ_TRANS)\n        [hreal_of_num_th;\n        hreal_add_th;\n        hreal_mul_th;\n        hreal_le_th;\n        hreal_inv_th])\n     [NADD_OF_NUM_EQ;\n     NADD_OF_NUM_LE;\n     NADD_OF_NUM_ADD;\n     NADD_OF_NUM_MUL;\n     NADD_LE_REFL;\n     NADD_LE_TRANS;\n     NADD_LE_ANTISYM;\n     NADD_LE_TOTAL;\n     NADD_LE_ADD;\n     NADD_LE_EXISTS;\n     NADD_ARCH;\n     NADD_ADD_SYM;\n     NADD_ADD_ASSOC;\n     NADD_ADD_LID;\n     NADD_ADD_LCANCEL;\n     NADD_MUL_SYM;\n     NADD_MUL_ASSOC;\n     NADD_MUL_LID;\n     NADD_LDISTRIB;\n     NADD_MUL_LINV;\n     NADD_INV_0]) 20)";
|miz})];;

(* ------------------------------------------------------------------------- *)
(* Consequential theorems needed later.                                      *)
(* ------------------------------------------------------------------------- *)

let HREAL_LE_EXISTS_DEF = Miz3_inline.prove
 (`!m n. m <= n <=> ?d. n = m + d`,
  ("@binding:realax.ml:1318:4:HREAL_LE_EXISTS_DEF:0", {miz|!(m:hreal) (n:hreal).
    (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal) =
    (?(d:hreal).
         (n:hreal) =
         (hreal_add:hreal->hreal->hreal) (m:hreal) (d:hreal)) [1]
proof
  !(n:hreal) (m:hreal).
      (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal) =
      (?(d:hreal).
           (n:hreal) =
           (hreal_add:hreal->hreal->hreal) (m:hreal) (d:hreal)) [2]
  proof
    let n m be hreal;
    (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal)
    ==> (?(d:hreal).
             (n:hreal) =
             (hreal_add:hreal->hreal->hreal) (m:hreal) (d:hreal)) [3]
      by REWRITE_TAC [HREAL_LE_EXISTS];
    !(d:hreal).
    (hreal_le:hreal->hreal->bool) (m:hreal)
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (d:hreal)) [4]
    proof
      let d be hreal;
    qed by REWRITE_TAC [HREAL_LE_ADD];
    (?(d:hreal).
         (n:hreal) =
         (hreal_add:hreal->hreal->hreal) (m:hreal) (d:hreal))
    ==> (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN SUBST1_TAC)),4;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HREAL_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n = m + p) <=> (n = p)`,
  ("@binding:realax.ml:1323:4:HREAL_EQ_ADD_LCANCEL:0", {miz|!(m:hreal) (n:hreal) (p:hreal).
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal) =
     (hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal)) =
    (n:hreal) =
    (p:hreal) [1]
proof
  let m n p be hreal;
  (hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal) =
  (hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal)
  ==> (n:hreal) = (p:hreal) [2] by REWRITE_TAC [HREAL_ADD_LCANCEL];
  (hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal) =
  (hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal) [3] by REFL_TAC;
  (n:hreal) = (p:hreal)
  ==> (hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal) =
      (hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
|miz}));;

let HREAL_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p = n + p) <=> (m = n)`,
  ("@binding:realax.ml:1328:4:HREAL_EQ_ADD_RCANCEL:0", {miz|!(m:hreal) (n:hreal) (p:hreal).
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal) =
     (hreal_add:hreal->hreal->hreal) (n:hreal) (p:hreal)) =
    (m:hreal) =
    (n:hreal) [1]
proof
  !(m:hreal) (n:hreal) (p:hreal).
      ((hreal_add:hreal->hreal->hreal) (p:hreal) (m:hreal) =
       (hreal_add:hreal->hreal->hreal) (p:hreal) (n:hreal)) =
      (m:hreal) =
      (n:hreal) [2] by REWRITE_TAC [HREAL_EQ_ADD_LCANCEL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),2;
|miz}));;

let HREAL_LE_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n <= m + p) <=> (n <= p)`,
  ("@binding:realax.ml:1332:4:HREAL_LE_ADD_LCANCEL:0", {miz|!(m:hreal) (n:hreal) (p:hreal).
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal))
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal)) =
    (hreal_le:hreal->hreal->bool) (n:hreal) (p:hreal) [1] by REWRITE_TAC [HREAL_LE_EXISTS_DEF; GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL];
|miz}));;

let HREAL_LE_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p <= n + p) <=> (m <= n)`,
  ("@binding:realax.ml:1337:4:HREAL_LE_ADD_RCANCEL:0", {miz|!(m:hreal) (n:hreal) (p:hreal).
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal))
    ((hreal_add:hreal->hreal->hreal) (n:hreal) (p:hreal)) =
    (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal) [1]
proof
  !(m:hreal) (n:hreal) (p:hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p:hreal) (m:hreal))
      ((hreal_add:hreal->hreal->hreal) (p:hreal) (n:hreal)) =
      (hreal_le:hreal->hreal->bool) (m:hreal) (n:hreal) [2]
    by MATCH_ACCEPT_TAC HREAL_LE_ADD_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),2;
|miz}));;

let HREAL_ADD_RID = Miz3_inline.prove
 (`!n. n + &0 = n`,
  ("@binding:realax.ml:1341:4:HREAL_ADD_RID:0", {miz|!(n:hreal).
    (hreal_add:hreal->hreal->hreal) (n:hreal)
    ((hreal_of_num:num->hreal) 0) =
    (n:hreal) [1]
proof
  !(n:hreal).
      (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (n:hreal) =
      (n:hreal) [2] by MATCH_ACCEPT_TAC HREAL_ADD_LID;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),2;
|miz}));;

let HREAL_ADD_RDISTRIB = Miz3_inline.prove
 (`!m n p. (m + n) * p = m * p + n * p`,
  ("@binding:realax.ml:1345:4:HREAL_ADD_RDISTRIB:0", {miz|!(m:hreal) (n:hreal) (p:hreal).
    (hreal_mul:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal))
    (p:hreal) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_mul:hreal->hreal->hreal) (m:hreal) (p:hreal))
    ((hreal_mul:hreal->hreal->hreal) (n:hreal) (p:hreal)) [1]
proof
  !(m:hreal) (n:hreal) (p:hreal).
      (hreal_mul:hreal->hreal->hreal) (p:hreal)
      ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal)) =
      (hreal_add:hreal->hreal->hreal)
      ((hreal_mul:hreal->hreal->hreal) (p:hreal) (m:hreal))
      ((hreal_mul:hreal->hreal->hreal) (p:hreal) (n:hreal)) [2]
    by MATCH_ACCEPT_TAC HREAL_ADD_LDISTRIB;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_MUL_SYM]),2;
|miz}));;

let HREAL_MUL_LZERO = Miz3_inline.prove
 (`!m. &0 * m = &0`,
  ("@binding:realax.ml:1349:4:HREAL_MUL_LZERO:0", {miz|!(m:hreal).
    (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
    (m:hreal) =
    (hreal_of_num:num->hreal) 0 [1]
proof
  let m be hreal;
  (hreal_of_num:num->hreal) 0 =
  (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  (m:hreal)
  ==> (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (m:hreal) =
      (hreal_of_num:num->hreal) 0 [2] by DISCH_THEN ((o) ACCEPT_TAC SYM);
  (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
  (m:hreal)) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  (m:hreal))
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
  (m:hreal))
  ==> (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (m:hreal) =
      (hreal_of_num:num->hreal) 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_EQ_ADD_RCANCEL]),2;
  (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
  (m:hreal) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  (m:hreal))
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
  (m:hreal))
  ==> (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (m:hreal) =
      (hreal_of_num:num->hreal) 0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_LID]),3;
  (hreal_mul:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  ((hreal_of_num:num->hreal) 1))
  (m:hreal) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
  (m:hreal))
  ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
  (m:hreal))
  ==> (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (m:hreal) =
      (hreal_of_num:num->hreal) 0 [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_LID]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term "(hreal_of_num:num->hreal) 0";
     parse_term "(hreal_of_num:num->hreal) 1";
     parse_term "m:hreal"] HREAL_ADD_RDISTRIB)),5;
|miz}));;

let HREAL_MUL_RZERO = Miz3_inline.prove
 (`!m. m * &0 = &0`,
  ("@binding:realax.ml:1357:4:HREAL_MUL_RZERO:0", {miz|!(m:hreal).
    (hreal_mul:hreal->hreal->hreal) (m:hreal)
    ((hreal_of_num:num->hreal) 0) =
    (hreal_of_num:num->hreal) 0 [1]
proof
  !(m:hreal).
      (hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (m:hreal) =
      (hreal_of_num:num->hreal) 0 [2]
    by MATCH_ACCEPT_TAC HREAL_MUL_LZERO;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_MUL_SYM]),2;
|miz}));;

let HREAL_ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  ("@binding:realax.ml:1361:4:HREAL_ADD_AC:0", {miz|parameter n m p be hreal;
(hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal) =
(hreal_add:hreal->hreal->hreal) (n:hreal) (m:hreal) /\
(hreal_add:hreal->hreal->hreal)
((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal))
(p:hreal) =
(hreal_add:hreal->hreal->hreal) (m:hreal)
((hreal_add:hreal->hreal->hreal) (n:hreal) (p:hreal)) /\
(hreal_add:hreal->hreal->hreal) (m:hreal)
((hreal_add:hreal->hreal->hreal) (n:hreal) (p:hreal)) =
(hreal_add:hreal->hreal->hreal) (n:hreal)
((hreal_add:hreal->hreal->hreal) (m:hreal) (p:hreal)) [1]
proof
  (hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal) =
  (hreal_add:hreal->hreal->hreal) (n:hreal) (m:hreal) [2]
    by MATCH_ACCEPT_TAC HREAL_ADD_SYM;
  (hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal)) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (n:hreal) (m:hreal)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),2;
  (hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (m:hreal) (n:hreal))
  (p:hreal) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (n:hreal) (m:hreal))
  (p:hreal) [4] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_ASSOC; EQT_INTRO (SPEC_ALL HREAL_ADD_SYM)]),4;
|miz}));;

let HREAL_LE_ADD2 = Miz3_inline.prove
 (`!a b c d. a <= b /\ c <= d ==> a + c <= b + d`,
  ("@binding:realax.ml:1368:4:HREAL_LE_ADD2:0", {miz|!(a:hreal) (b:hreal) (c:hreal) (d:hreal).
    (hreal_le:hreal->hreal->bool) (a:hreal) (b:hreal) /\
    (hreal_le:hreal->hreal->bool) (c:hreal) (d:hreal)
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal) (a:hreal) (c:hreal))
        ((hreal_add:hreal->hreal->hreal) (b:hreal) (d:hreal)) [1]
proof
  !(a:hreal) (c:hreal) (b:hreal) (d:hreal).
      (hreal_le:hreal->hreal->bool) (a:hreal) (b:hreal) /\
      (hreal_le:hreal->hreal->bool) (c:hreal) (d:hreal)
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal) (a:hreal) (c:hreal))
          ((hreal_add:hreal->hreal->hreal) (b:hreal) (d:hreal)) [2]
  proof
    let a c b d be hreal;
    !(d2:hreal) (d1:hreal).
        (d:hreal) =
        (hreal_add:hreal->hreal->hreal) (c:hreal) (d2:hreal)
        ==> (b:hreal) =
            (hreal_add:hreal->hreal->hreal) (a:hreal) (d1:hreal)
        ==> (?(d':hreal).
                 (hreal_add:hreal->hreal->hreal) (b:hreal) (d:hreal) =
                 (hreal_add:hreal->hreal->hreal)
                 ((hreal_add:hreal->hreal->hreal) (a:hreal) (c:hreal))
                 (d':hreal)) [3]
    proof
      let d2 d1 be hreal;
      assume (d:hreal) =
             (hreal_add:hreal->hreal->hreal) (c:hreal) (d2:hreal) [4];
      assume (b:hreal) =
             (hreal_add:hreal->hreal->hreal) (a:hreal) (d1:hreal) [5];
      (hreal_add:hreal->hreal->hreal) (b:hreal) (d:hreal) =
      (hreal_add:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (a:hreal) (c:hreal))
      ((hreal_add:hreal->hreal->hreal) (d1:hreal) (d2:hreal)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HREAL_ADD_AC]),5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "(hreal_add:hreal->hreal->hreal) (d1:hreal) (d2:hreal)")),5,4,6;
    (?(d':hreal).
         (b:hreal) =
         (hreal_add:hreal->hreal->hreal) (a:hreal) (d':hreal)) /\
    (?(d':hreal).
         (d:hreal) =
         (hreal_add:hreal->hreal->hreal) (c:hreal) (d':hreal))
    ==> (?(d':hreal).
             (hreal_add:hreal->hreal->hreal) (b:hreal) (d:hreal) =
             (hreal_add:hreal->hreal->hreal)
             ((hreal_add:hreal->hreal->hreal) (a:hreal) (c:hreal))
             (d':hreal)) [7] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "d1:hreal"))
     (X_CHOOSE_TAC (parse_term "d2:hreal")))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_LE_EXISTS_DEF]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HREAL_LE_MUL_RCANCEL_IMP = Miz3_inline.prove
 (`!a b c. a <= b ==> a * c <= b * c`,
  ("@binding:realax.ml:1375:4:HREAL_LE_MUL_RCANCEL_IMP:0", {miz|!(a:hreal) (b:hreal) (c:hreal).
    (hreal_le:hreal->hreal->bool) (a:hreal) (b:hreal)
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_mul:hreal->hreal->hreal) (a:hreal) (c:hreal))
        ((hreal_mul:hreal->hreal->hreal) (b:hreal) (c:hreal)) [1]
proof
  let a b c be hreal;
  !(d:hreal).
      ?(d':hreal).
          (hreal_mul:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal) (a:hreal) (d:hreal))
          (c:hreal) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_mul:hreal->hreal->hreal) (a:hreal) (c:hreal))
          (d':hreal) [2]
  proof
    let d be hreal;
    (hreal_mul:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (a:hreal) (d:hreal))
    (c:hreal) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_mul:hreal->hreal->hreal) (a:hreal) (c:hreal))
    ((hreal_mul:hreal->hreal->hreal) (d:hreal) (c:hreal)) [3]
      by REWRITE_TAC [HREAL_ADD_RDISTRIB];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(hreal_mul:hreal->hreal->hreal) (d:hreal) (c:hreal)")),3;
  (?(d:hreal).
       (b:hreal) = (hreal_add:hreal->hreal->hreal) (a:hreal) (d:hreal))
  ==> (?(d:hreal).
           (hreal_mul:hreal->hreal->hreal) (b:hreal) (c:hreal) =
           (hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (a:hreal) (c:hreal))
           (d:hreal)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:hreal") SUBST1_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_LE_EXISTS_DEF]),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define operations on representatives of signed reals.                     *)
(* ------------------------------------------------------------------------- *)

let treal_of_num = new_definition
  `treal_of_num n = (&n, &0)`;;

let treal_neg = new_definition
  `treal_neg ((x:hreal),(y:hreal)) = (y,x)`;;

let treal_add = new_definition
  `(x1,y1) treal_add (x2,y2) = (x1 + x2, y1 + y2)`;;

let treal_mul = new_definition
  `(x1,y1) treal_mul (x2,y2) = ((x1 * x2) + (y1 * y2),(x1 * y2) + (y1 * x2))`;;

let treal_le = new_definition
  `(x1,y1) treal_le (x2,y2) <=> x1 + y2 <= x2 + y1`;;

let treal_inv = new_definition
  `treal_inv(x,y) = if x = y then (&0, &0)
                    else if y <= x then (inv(@d. x = y + d), &0)
                    else (&0, inv(@d. y = x + d))`;;

(* ------------------------------------------------------------------------- *)
(* Define the equivalence relation and prove it *is* one.                    *)
(* ------------------------------------------------------------------------- *)

let treal_eq = new_definition
  `(x1,y1) treal_eq (x2,y2) <=> (x1 + y2 = x2 + y1)`;;

let TREAL_EQ_REFL = Miz3_inline.prove
 (`!x. x treal_eq x`,
  ("@binding:realax.ml:1412:4:TREAL_EQ_REFL:0", {miz|!(x:hreal#hreal). (x:hreal#hreal) treal_eq (x:hreal#hreal) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_eq];
|miz}));;

let TREAL_EQ_SYM = Miz3_inline.prove
 (`!x y. x treal_eq y <=> y treal_eq x`,
  ("@binding:realax.ml:1416:4:TREAL_EQ_SYM:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    ((x:hreal#hreal) treal_eq (y:hreal#hreal)) =
    ((y:hreal#hreal) treal_eq (x:hreal#hreal)) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_eq; EQ_SYM_EQ];
|miz}));;

let TREAL_EQ_TRANS = Miz3_inline.prove
 (`!x y z. x treal_eq y /\ y treal_eq z ==> x treal_eq z`,
  ("@binding:realax.ml:1420:4:TREAL_EQ_TRANS:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (x:hreal#hreal) treal_eq (y:hreal#hreal) /\
    (y:hreal#hreal) treal_eq (z:hreal#hreal)
    ==> (x:hreal#hreal) treal_eq (z:hreal#hreal) [1]
proof
  !(p1':hreal) (p2':hreal) (p1:hreal) (p2'':hreal) (p1'':hreal) (p2:hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal) /\
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal)
      ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
          (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [2]
  proof
    let p1' p2' p1 p2'' p1'' p2 be hreal;
    (hreal_add:hreal->hreal->hreal) (p2'':hreal) (p1:hreal) =
    (hreal_add:hreal->hreal->hreal) (p2:hreal) (p1'':hreal)
    ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
    (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [3]
      by DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [HREAL_ADD_SYM]));
    (hreal_add:hreal->hreal->hreal) (p2'':hreal)
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal)) =
    (hreal_add:hreal->hreal->hreal) (p2:hreal)
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
    ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
        (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_ASSOC; HREAL_EQ_ADD_RCANCEL]),3;
    (hreal_add:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal)) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
    ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
        (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL]),4;
    (hreal_add:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
    ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal)) =
    (hreal_add:hreal->hreal->hreal)
    ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
    ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
        (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [6]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [HREAL_ADD_SYM]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o)
     ((o) ((o) MP_TAC MK_COMB)
        (f_f_ (AP_TERM (parse_term "(hreal_add:hreal->hreal->hreal)")) I))
     CONJ_PAIR)),6;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal) /\
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal)
      ==> (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal) =
          (hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_eq]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful to avoid unnecessary use of the equivalence relation.              *)
(* ------------------------------------------------------------------------- *)

let TREAL_EQ_AP = Miz3_inline.prove
 (`!x y. (x = y) ==> x treal_eq y`,
  ("@binding:realax.ml:1433:4:TREAL_EQ_AP:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) = (y:hreal#hreal)
    ==> (x:hreal#hreal) treal_eq (y:hreal#hreal) [1] by SIMP_TAC [TREAL_EQ_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Commutativity properties for injector.                                    *)
(* ------------------------------------------------------------------------- *)

let TREAL_OF_NUM_EQ = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_eq treal_of_num n) <=> (m = n)`,
  ("@binding:realax.ml:1441:4:TREAL_OF_NUM_EQ:0", {miz|!(m:num) (n:num).
    ((treal_of_num:num->hreal#hreal) (m:num) treal_eq
     (treal_of_num:num->hreal#hreal) (n:num)) =
    (m:num) =
    (n:num) [1] by REWRITE_TAC [treal_of_num; treal_eq; HREAL_OF_NUM_EQ; HREAL_ADD_RID];
|miz}));;

let TREAL_OF_NUM_LE = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_le treal_of_num n) <=> m <= n`,
  ("@binding:realax.ml:1445:4:TREAL_OF_NUM_LE:0", {miz|!(m:num) (n:num).
    ((treal_of_num:num->hreal#hreal) (m:num) treal_le
     (treal_of_num:num->hreal#hreal) (n:num)) =
    ((m:num) <= (n:num)) [1] by REWRITE_TAC [treal_of_num; treal_le; HREAL_OF_NUM_LE; HREAL_ADD_RID];
|miz}));;

let TREAL_OF_NUM_ADD = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_add treal_of_num n) treal_eq
         (treal_of_num(m + n))`,
  ("@binding:realax.ml:1449:4:TREAL_OF_NUM_ADD:0", {miz|!(m:num) (n:num).
    (treal_of_num:num->hreal#hreal) (m:num) treal_add
    (treal_of_num:num->hreal#hreal) (n:num) treal_eq
    (treal_of_num:num->hreal#hreal) ((m:num) + (n:num)) [1] by REWRITE_TAC
  [treal_of_num;
  treal_eq;
  treal_add;
  HREAL_OF_NUM_ADD;
  HREAL_ADD_RID;
  ADD_CLAUSES];
|miz}));;

let TREAL_OF_NUM_MUL = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_mul treal_of_num n) treal_eq
         (treal_of_num(m * n))`,
  ("@binding:realax.ml:1455:4:TREAL_OF_NUM_MUL:0", {miz|!(m:num) (n:num).
    (treal_of_num:num->hreal#hreal) (m:num) treal_mul
    (treal_of_num:num->hreal#hreal) (n:num) treal_eq
    (treal_of_num:num->hreal#hreal) ((m:num) * (n:num)) [1] by REWRITE_TAC
  [treal_of_num;
  treal_eq;
  treal_mul;
  HREAL_OF_NUM_MUL;
  HREAL_MUL_RZERO;
  HREAL_MUL_LZERO;
  HREAL_ADD_RID;
  HREAL_ADD_LID;
  HREAL_ADD_RID;
  MULT_CLAUSES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Strong forms of equality are useful to simplify welldefinedness proofs.   *)
(* ------------------------------------------------------------------------- *)

let TREAL_ADD_SYM_EQ = Miz3_inline.prove
 (`!x y. x treal_add y = y treal_add x`,
  ("@binding:realax.ml:1466:4:TREAL_ADD_SYM_EQ:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_add (y:hreal#hreal) =
    (y:hreal#hreal) treal_add (x:hreal#hreal) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_add; PAIR_EQ; HREAL_ADD_SYM];
|miz}));;

let TREAL_MUL_SYM_EQ = Miz3_inline.prove
 (`!x y. x treal_mul y = y treal_mul x`,
  ("@binding:realax.ml:1470:4:TREAL_MUL_SYM_EQ:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_mul (y:hreal#hreal) =
    (y:hreal#hreal) treal_mul (x:hreal#hreal) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_mul; HREAL_MUL_SYM; HREAL_ADD_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove the properties of operations on representatives.                    *)
(* ------------------------------------------------------------------------- *)

let TREAL_ADD_SYM = Miz3_inline.prove
 (`!x y. (x treal_add y) treal_eq (y treal_add x)`,
  ("@binding:realax.ml:1478:4:TREAL_ADD_SYM:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_add (y:hreal#hreal) treal_eq
    (y:hreal#hreal) treal_add (x:hreal#hreal) [1]
proof
  !(y:hreal#hreal) (x:hreal#hreal).
      (x:hreal#hreal) treal_add (y:hreal#hreal) treal_eq
      (y:hreal#hreal) treal_add (x:hreal#hreal) [2]
  proof
    let y x be hreal#hreal;
    (x:hreal#hreal) treal_add (y:hreal#hreal) =
    (y:hreal#hreal) treal_add (x:hreal#hreal) [3]
      by MATCH_ACCEPT_TAC TREAL_ADD_SYM_EQ;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC TREAL_EQ_AP),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let TREAL_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. (x treal_add (y treal_add z)) treal_eq
           ((x treal_add y) treal_add z)`,
  ("@binding:realax.ml:1483:4:TREAL_ADD_ASSOC:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (x:hreal#hreal) treal_add (y:hreal#hreal) treal_add (z:hreal#hreal) treal_eq
    ((x:hreal#hreal) treal_add (y:hreal#hreal)) treal_add
    (z:hreal#hreal) [1] by SIMP_TAC [FORALL_PAIR_THM; TREAL_EQ_AP; treal_add; HREAL_ADD_ASSOC];
|miz}));;

let TREAL_ADD_LID = Miz3_inline.prove
 (`!x. ((treal_of_num 0) treal_add x) treal_eq x`,
  ("@binding:realax.ml:1488:4:TREAL_ADD_LID:0", {miz|!(x:hreal#hreal).
    (treal_of_num:num->hreal#hreal) 0 treal_add (x:hreal#hreal) treal_eq
    (x:hreal#hreal) [1] by REWRITE_TAC
  [FORALL_PAIR_THM; treal_of_num; treal_add; treal_eq; HREAL_ADD_LID];
|miz}));;

let TREAL_ADD_LINV = Miz3_inline.prove
 (`!x. ((treal_neg x) treal_add x) treal_eq (treal_of_num 0)`,
  ("@binding:realax.ml:1493:4:TREAL_ADD_LINV:0", {miz|!(x:hreal#hreal).
    (treal_neg:hreal#hreal->hreal#hreal) (x:hreal#hreal) treal_add
    (x:hreal#hreal) treal_eq
    (treal_of_num:num->hreal#hreal) 0 [1] by REWRITE_TAC
  [FORALL_PAIR_THM;
  treal_neg;
  treal_add;
  treal_eq;
  treal_of_num;
  HREAL_ADD_LID;
  HREAL_ADD_RID;
  HREAL_ADD_SYM];
|miz}));;

let TREAL_MUL_SYM = Miz3_inline.prove
 (`!x y. (x treal_mul y) treal_eq (y treal_mul x)`,
  ("@binding:realax.ml:1498:4:TREAL_MUL_SYM:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_mul (y:hreal#hreal) treal_eq
    (y:hreal#hreal) treal_mul (x:hreal#hreal) [1] by SIMP_TAC [TREAL_EQ_AP; TREAL_MUL_SYM_EQ];
|miz}));;

let TREAL_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. (x treal_mul (y treal_mul z)) treal_eq
           ((x treal_mul y) treal_mul z)`,
  ("@binding:realax.ml:1502:4:TREAL_MUL_ASSOC:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (x:hreal#hreal) treal_mul (y:hreal#hreal) treal_mul (z:hreal#hreal) treal_eq
    ((x:hreal#hreal) treal_mul (y:hreal#hreal)) treal_mul
    (z:hreal#hreal) [1] by SIMP_TAC
  [FORALL_PAIR_THM;
  TREAL_EQ_AP;
  treal_mul;
  HREAL_ADD_LDISTRIB;
  HREAL_ADD_RDISTRIB;
  GSYM HREAL_MUL_ASSOC;
  HREAL_ADD_AC];
|miz}));;

let TREAL_MUL_LID = Miz3_inline.prove
 (`!x. ((treal_of_num 1) treal_mul x) treal_eq x`,
  ("@binding:realax.ml:1508:4:TREAL_MUL_LID:0", {miz|!(x:hreal#hreal).
    (treal_of_num:num->hreal#hreal) 1 treal_mul (x:hreal#hreal) treal_eq
    (x:hreal#hreal) [1]
proof
  !(p1:hreal) (p2:hreal).
      (hreal_add:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal)
       ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
       (p1:hreal))
      ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p2:hreal)))
      (p2:hreal) =
      (hreal_add:hreal->hreal->hreal) (p1:hreal)
      ((hreal_add:hreal->hreal->hreal)
       ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
       (p2:hreal))
      ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p1:hreal))) [2]
    by REWRITE_TAC [HREAL_MUL_LZERO; HREAL_MUL_LID; HREAL_ADD_LID; HREAL_ADD_RID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORALL_PAIR_THM; treal_of_num; treal_mul; treal_eq]),2;
|miz}));;

let TREAL_ADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. (x treal_mul (y treal_add z)) treal_eq
           ((x treal_mul y) treal_add (x treal_mul z))`,
  ("@binding:realax.ml:1513:4:TREAL_ADD_LDISTRIB:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (x:hreal#hreal) treal_mul
    ((y:hreal#hreal) treal_add (z:hreal#hreal)) treal_eq
    (x:hreal#hreal) treal_mul (y:hreal#hreal) treal_add
    (x:hreal#hreal) treal_mul (z:hreal#hreal) [1] by SIMP_TAC
  [FORALL_PAIR_THM;
  TREAL_EQ_AP;
  treal_mul;
  treal_add;
  HREAL_ADD_LDISTRIB;
  PAIR_EQ;
  HREAL_ADD_AC];
|miz}));;

let TREAL_LE_REFL = Miz3_inline.prove
 (`!x. x treal_le x`,
  ("@binding:realax.ml:1519:4:TREAL_LE_REFL:0", {miz|!(x:hreal#hreal). (x:hreal#hreal) treal_le (x:hreal#hreal) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_le; HREAL_LE_REFL];
|miz}));;

let TREAL_LE_ANTISYM = Miz3_inline.prove
 (`!x y. x treal_le y /\ y treal_le x <=> (x treal_eq y)`,
  ("@binding:realax.ml:1523:4:TREAL_LE_ANTISYM:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    ((x:hreal#hreal) treal_le (y:hreal#hreal) /\
     (y:hreal#hreal) treal_le (x:hreal#hreal)) =
    ((x:hreal#hreal) treal_eq (y:hreal#hreal)) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_le; treal_eq; HREAL_LE_ANTISYM];
|miz}));;

let TREAL_LE_TRANS = Miz3_inline.prove
 (`!x y z. x treal_le y /\ y treal_le z ==> x treal_le z`,
  ("@binding:realax.ml:1527:4:TREAL_LE_TRANS:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (x:hreal#hreal) treal_le (y:hreal#hreal) /\
    (y:hreal#hreal) treal_le (z:hreal#hreal)
    ==> (x:hreal#hreal) treal_le (z:hreal#hreal) [1]
proof
  !(p1':hreal) (p2':hreal) (p1:hreal) (p2'':hreal) (p1'':hreal) (p2:hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)) /\
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
          ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [2]
  proof
    let p1' p2' p1 p2'' p1'' p2 be hreal;
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal) (p2'':hreal) (p1:hreal))
    ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p1'':hreal))
    ==> (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [3]
      by DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [HREAL_ADD_SYM]));
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal) (p2'':hreal)
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal)))
    ((hreal_add:hreal->hreal->hreal) (p2:hreal)
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal)))
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
        ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_ASSOC; HREAL_LE_ADD_RCANCEL]),3;
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal)
     ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
    ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal)))
    ((hreal_add:hreal->hreal->hreal)
     ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal)))
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
        ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL]),4;
    (hreal_le:hreal->hreal->bool)
    ((hreal_add:hreal->hreal->hreal)
     ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
    ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal)))
    ((hreal_add:hreal->hreal->hreal)
     ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
    ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal)))
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
        ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [HREAL_ADD_SYM]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HREAL_LE_ADD2))),6;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)) /\
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
          ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2:hreal)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_le]),7;
|miz}));;

let TREAL_LE_TOTAL = Miz3_inline.prove
 (`!x y. x treal_le y \/ y treal_le x`,
  ("@binding:realax.ml:1536:4:TREAL_LE_TOTAL:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_le (y:hreal#hreal) \/
    (y:hreal#hreal) treal_le (x:hreal#hreal) [1] by REWRITE_TAC [FORALL_PAIR_THM; treal_le; HREAL_LE_TOTAL];
|miz}));;

let TREAL_LE_LADD_IMP = Miz3_inline.prove
 (`!x y z. (y treal_le z) ==> (x treal_add y) treal_le (x treal_add z)`,
  ("@binding:realax.ml:1540:4:TREAL_LE_LADD_IMP:0", {miz|!(x:hreal#hreal) (y:hreal#hreal) (z:hreal#hreal).
    (y:hreal#hreal) treal_le (z:hreal#hreal)
    ==> (x:hreal#hreal) treal_add (y:hreal#hreal) treal_le
        (x:hreal#hreal) treal_add (z:hreal#hreal) [1]
proof
  !(p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p2'':hreal) (p1':hreal))
      ((hreal_add:hreal->hreal->hreal) (p2':hreal) (p1'':hreal))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2'':hreal))
          (p1':hreal))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2':hreal))
          (p1'':hreal)) [2]
    by REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL];
  !(p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal) (p1':hreal)
          ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal) (p1'':hreal)
          ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),2;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1'':hreal) (p2':hreal))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p1':hreal))
          ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
          ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_le; treal_add]),4;
|miz}));;

let TREAL_LE_MUL = Miz3_inline.prove
 (`!x y. (treal_of_num 0) treal_le x /\ (treal_of_num 0) treal_le y
         ==> (treal_of_num 0) treal_le (x treal_mul y)`,
  ("@binding:realax.ml:1547:4:TREAL_LE_MUL:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (treal_of_num:num->hreal#hreal) 0 treal_le (x:hreal#hreal) /\
    (treal_of_num:num->hreal#hreal) 0 treal_le (y:hreal#hreal)
    ==> (treal_of_num:num->hreal#hreal) 0 treal_le
        (x:hreal#hreal) treal_mul (y:hreal#hreal) [1]
proof
  !(p1:hreal) (p1':hreal) (p2:hreal) (p2':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p2:hreal))
      ((hreal_add:hreal->hreal->hreal) (p1:hreal)
      ((hreal_of_num:num->hreal) 0)) /\
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p2':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1':hreal)
      ((hreal_of_num:num->hreal) 0))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_of_num:num->hreal) 0)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1':hreal))))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal)
            ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1':hreal))
           ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal)))
          ((hreal_of_num:num->hreal) 0)) [2]
  proof
    let p1 p1' p2 p2' be hreal;
    (hreal_le:hreal->hreal->bool) (p2:hreal) (p1:hreal)
    ==> (hreal_le:hreal->hreal->bool) (p2':hreal) (p1':hreal)
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1':hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [3]
    proof
      assume (hreal_le:hreal->hreal->bool) (p2:hreal) (p1:hreal) [4];
      !(d:hreal).
          (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal)
          ((hreal_add:hreal->hreal->hreal) (p2':hreal) (d:hreal))))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal)
           ((hreal_add:hreal->hreal->hreal) (p2':hreal) (d:hreal)))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [5]
      proof
        let d be hreal;
        (hreal_le:hreal->hreal->bool)
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (d:hreal))
        ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (d:hreal)) [6]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HREAL_LE_MUL_RCANCEL_IMP),4,4;
        (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (d:hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (d:hreal))) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HREAL_LE_ADD_LCANCEL]),4,6;
        (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (d:hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (d:hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM]),4,7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HREAL_ADD_LDISTRIB; HREAL_LE_ADD_LCANCEL; GSYM HREAL_ADD_ASSOC]),4,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (MATCH_MP HREAL_LE_EXISTS))),4,5;
    (hreal_le:hreal->hreal->bool) (p2:hreal) (p1:hreal) /\
    (hreal_le:hreal->hreal->bool) (p2':hreal) (p1':hreal)
    ==> (hreal_le:hreal->hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1':hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID]),9;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal).
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p2:hreal))
      ((hreal_add:hreal->hreal->hreal) (p1:hreal)
      ((hreal_of_num:num->hreal) 0)) /\
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (p2':hreal))
      ((hreal_add:hreal->hreal->hreal) (p1':hreal)
      ((hreal_of_num:num->hreal) 0))
      ==> (hreal_le:hreal->hreal->bool)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_of_num:num->hreal) 0)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1':hreal))))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal)
            ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1':hreal))
           ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2':hreal)))
          ((hreal_of_num:num->hreal) 0)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_of_num; treal_le; treal_mul]),10;
|miz}));;

let TREAL_INV_0 = Miz3_inline.prove
 (`treal_inv (treal_of_num 0) treal_eq (treal_of_num 0)`,
  ("@binding:realax.ml:1560:4:TREAL_INV_0:0", {miz|(treal_inv:hreal#hreal->hreal#hreal)
((treal_of_num:num->hreal#hreal) 0) treal_eq
(treal_of_num:num->hreal#hreal) 0 [1] by REWRITE_TAC [treal_inv; treal_eq; treal_of_num];
|miz}));;

let TREAL_MUL_LINV = Miz3_inline.prove
 (`!x. ~(x treal_eq treal_of_num 0) ==>
        (treal_inv(x) treal_mul x) treal_eq (treal_of_num 1)`,
  ("@binding:realax.ml:1564:4:TREAL_MUL_LINV:0", {miz|!(x:hreal#hreal).
    ~((x:hreal#hreal) treal_eq (treal_of_num:num->hreal#hreal) 0)
    ==> (treal_inv:hreal#hreal->hreal#hreal) (x:hreal#hreal) treal_mul
        (x:hreal#hreal) treal_eq
        (treal_of_num:num->hreal#hreal) 1 [1]
proof
  !(x:hreal) (y:hreal).
      ~((x:hreal),(y:hreal) treal_eq (treal_of_num:num->hreal#hreal) 0)
      ==> (treal_inv:hreal#hreal->hreal#hreal) ((x:hreal),(y:hreal)) treal_mul
          ((x:hreal),(y:hreal)) treal_eq
          (treal_of_num:num->hreal#hreal) 1 [2]
  proof
    let x y be hreal;
    ~((x:hreal) = (y:hreal))
    ==> (if (x:hreal) = (y:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x:hreal)
                        (d:hreal))) treal_mul
        ((x:hreal),(y:hreal)) treal_eq
        (hreal_of_num:num->hreal) 1,(hreal_of_num:num->hreal) 0 [3]
    proof
      assume ~((x:hreal) = (y:hreal)) [4];
      (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
      ==> ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)),
           (hreal_of_num:num->hreal) 0) treal_mul
          ((x:hreal),(y:hreal)) treal_eq
          (hreal_of_num:num->hreal) 1,(hreal_of_num:num->hreal) 0 [5]
      proof
        assume (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal) [6];
        (hreal_add:hreal->hreal->hreal) (y:hreal)
        (@(d:hreal).
             (x:hreal) =
             (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)) =
        (x:hreal)
        ==> (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            ((hreal_add:hreal->hreal->hreal) (y:hreal)
            (@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal))) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (x:hreal) =
                  (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            (y:hreal)) [7]
        proof
          assume (hreal_add:hreal->hreal->hreal) (y:hreal)
                 (@(d:hreal).
                      (x:hreal) =
                      (hreal_add:hreal->hreal->hreal) (y:hreal)
                      (d:hreal)) =
                 (x:hreal) [8];
          (hreal_add:hreal->hreal->hreal) (y:hreal)
          ((hreal_of_num:num->hreal) 0) =
          (x:hreal)
          ==> (F:bool) [9]
          proof
            assume (hreal_add:hreal->hreal->hreal) (y:hreal)
                   ((hreal_of_num:num->hreal) 0) =
                   (x:hreal) [10];
            (hreal_add:hreal->hreal->hreal) (y:hreal)
            ((hreal_of_num:num->hreal) 0) =
            (x:hreal)
            ==> (F:bool) [11]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HREAL_ADD_RID]),4,6;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),4,6,10,11;
          ~((@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)) =
            (hreal_of_num:num->hreal) 0) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,6,8,9;
          (hreal_mul:hreal->hreal->hreal)
          ((hreal_inv:hreal->hreal)
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)) =
          (hreal_of_num:num->hreal) 1 [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC HREAL_MUL_LINV),4,6,8,12;
          (hreal_add:hreal->hreal->hreal)
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (y:hreal))
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal))) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (y:hreal))
          ((hreal_of_num:num->hreal) 1) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),4,6,8,13;
          (hreal_add:hreal->hreal->hreal)
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (y:hreal))
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal))) =
          (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
          ((hreal_mul:hreal->hreal->hreal)
           ((hreal_inv:hreal->hreal)
           (@(d:hreal).
                (x:hreal) =
                (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
          (y:hreal)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM]),4,6,8,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [HREAL_ADD_LDISTRIB]),4,6,8,15;
        (x:hreal) =
        (hreal_add:hreal->hreal->hreal) (y:hreal)
        (@(d:hreal).
             (x:hreal) =
             (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal))
        ==> (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            (x:hreal) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (x:hreal) =
                  (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            (y:hreal)) [16] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (ASSUME_TAC (SYM th))
       (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]))),4,6,7;
        (?(d:hreal).
             (x:hreal) =
             (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal))
        ==> (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            (x:hreal) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (x:hreal) =
                  (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
            (y:hreal)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC SELECT_RULE)),4,6,16;
        (hreal_mul:hreal->hreal->hreal)
        ((hreal_inv:hreal->hreal)
        (@(d:hreal).
             (x:hreal) =
             (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
        (x:hreal) =
        (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_inv:hreal->hreal)
         (@(d:hreal).
              (x:hreal) =
              (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
        (y:hreal)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP HREAL_LE_EXISTS))),4,6,17;
        (hreal_add:hreal->hreal->hreal)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal)
          ((hreal_inv:hreal->hreal)
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
         (x:hreal))
        ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
        (y:hreal)))
        ((hreal_of_num:num->hreal) 0) =
        (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal)
          ((hreal_inv:hreal->hreal)
          (@(d:hreal).
               (x:hreal) =
               (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)))
         (y:hreal))
        ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
        (x:hreal))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID; HREAL_MUL_LZERO; HREAL_MUL_RZERO]),4,6,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (PURE_REWRITE_TAC [treal_mul; treal_eq]),4,6,19;
      ~(hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
      ==> ((hreal_of_num:num->hreal) 0,
           (hreal_inv:hreal->hreal)
           (@(d:hreal).
                (y:hreal) =
                (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))) treal_mul
          ((x:hreal),(y:hreal)) treal_eq
          (hreal_of_num:num->hreal) 1,(hreal_of_num:num->hreal) 0 [20]
      proof
        assume ~(hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal) [21];
        (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal)
        ==> (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (y:hreal) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal)) [22]
        proof
          assume (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) [23];
          (hreal_add:hreal->hreal->hreal) (x:hreal)
          (@(d:hreal).
               (y:hreal) =
               (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =
          (y:hreal)
          ==> (hreal_mul:hreal->hreal->hreal)
              ((hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (y:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              ((hreal_add:hreal->hreal->hreal) (x:hreal)
              (@(d:hreal).
                   (y:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))) =
              (hreal_add:hreal->hreal->hreal)
              ((hreal_of_num:num->hreal) 1)
              ((hreal_mul:hreal->hreal->hreal)
               ((hreal_inv:hreal->hreal)
               (@(d:hreal).
                    (y:hreal) =
                    (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              (x:hreal)) [24]
          proof
            assume (hreal_add:hreal->hreal->hreal) (x:hreal)
                   (@(d:hreal).
                        (y:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x:hreal)
                        (d:hreal)) =
                   (y:hreal) [25];
            (hreal_add:hreal->hreal->hreal) (x:hreal)
            ((hreal_of_num:num->hreal) 0) =
            (y:hreal)
            ==> (F:bool) [26]
            proof
              assume (hreal_add:hreal->hreal->hreal) (x:hreal)
                     ((hreal_of_num:num->hreal) 0) =
                     (y:hreal) [27];
              (hreal_add:hreal->hreal->hreal) (x:hreal)
              ((hreal_of_num:num->hreal) 0) =
              (y:hreal)
              ==> (F:bool) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [HREAL_ADD_RID]),4,21,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),4,21,23,27,28;
            ~((@(d:hreal).
                   (y:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =
              (hreal_of_num:num->hreal) 0) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,21,23,25,26;
            (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =
            (hreal_of_num:num->hreal) 1 [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HREAL_MUL_LINV),4,21,23,25,29;
            (hreal_add:hreal->hreal->hreal)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal))
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal))
            ((hreal_of_num:num->hreal) 1) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,21,23,25,30;
            (hreal_add:hreal->hreal->hreal)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal))
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM]),4,21,23,25,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HREAL_ADD_LDISTRIB]),4,21,23,25,32;
          (y:hreal) =
          (hreal_add:hreal->hreal->hreal) (x:hreal)
          (@(d:hreal).
               (y:hreal) =
               (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))
          ==> (hreal_mul:hreal->hreal->hreal)
              ((hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (y:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              (y:hreal) =
              (hreal_add:hreal->hreal->hreal)
              ((hreal_of_num:num->hreal) 1)
              ((hreal_mul:hreal->hreal->hreal)
               ((hreal_inv:hreal->hreal)
               (@(d:hreal).
                    (y:hreal) =
                    (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              (x:hreal)) [33] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (ASSUME_TAC (SYM th))
       (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]))),4,21,23,24;
          (?(d:hreal).
               (y:hreal) =
               (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))
          ==> (hreal_mul:hreal->hreal->hreal)
              ((hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (y:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              (y:hreal) =
              (hreal_add:hreal->hreal->hreal)
              ((hreal_of_num:num->hreal) 1)
              ((hreal_mul:hreal->hreal->hreal)
               ((hreal_inv:hreal->hreal)
               (@(d:hreal).
                    (y:hreal) =
                    (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
              (x:hreal)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC SELECT_RULE)),4,21,23,33;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP HREAL_LE_EXISTS))),4,21,23,34;
        (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
        ==> (hreal_mul:hreal->hreal->hreal)
            ((hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (y:hreal) =
            (hreal_add:hreal->hreal->hreal)
            ((hreal_of_num:num->hreal) 1)
            ((hreal_mul:hreal->hreal->hreal)
             ((hreal_inv:hreal->hreal)
             (@(d:hreal).
                  (y:hreal) =
                  (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
            (x:hreal)) [35]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,21;
        (hreal_mul:hreal->hreal->hreal)
        ((hreal_inv:hreal->hreal)
        (@(d:hreal).
             (y:hreal) =
             (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
        (y:hreal) =
        (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_inv:hreal->hreal)
         (@(d:hreal).
              (y:hreal) =
              (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
        (x:hreal)) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "x:hreal"; parse_term "y:hreal"] HREAL_LE_TOTAL)),4,21,22,35;
        (hreal_add:hreal->hreal->hreal)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
         (x:hreal))
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_inv:hreal->hreal)
         (@(d:hreal).
              (y:hreal) =
              (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
        (y:hreal)))
        ((hreal_of_num:num->hreal) 0) =
        (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 1)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
         (y:hreal))
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_inv:hreal->hreal)
         (@(d:hreal).
              (y:hreal) =
              (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)))
        (x:hreal))) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID; HREAL_MUL_LZERO; HREAL_MUL_RZERO]),4,21,36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (PURE_REWRITE_TAC [treal_mul; treal_eq]),4,21,37;
      (if (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
       then (hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x:hreal) =
                 (hreal_add:hreal->hreal->hreal) (y:hreal) (d:hreal)),
            (hreal_of_num:num->hreal) 0
       else (hreal_of_num:num->hreal) 0,
            (hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (y:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal))) treal_mul
      ((x:hreal),(y:hreal)) treal_eq
      (hreal_of_num:num->hreal) 1,(hreal_of_num:num->hreal) 0 [38]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (PURE_ASM_REWRITE_TAC [COND_CLAUSES]),4,38;
    ~((hreal_add:hreal->hreal->hreal) (x:hreal)
      ((hreal_of_num:num->hreal) 0) =
      (hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (y:hreal))
    ==> (if (x:hreal) = (y:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (y:hreal) (x:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x:hreal)
                        (d:hreal))) treal_mul
        ((x:hreal),(y:hreal)) treal_eq
        (hreal_of_num:num->hreal) 1,(hreal_of_num:num->hreal) 0 [39]
      by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [treal_eq; treal_of_num; treal_mul; treal_inv]),39;
  !(p1:hreal) (p2:hreal).
      ~((p1:hreal),(p2:hreal) treal_eq
        (treal_of_num:num->hreal#hreal) 0)
      ==> (treal_inv:hreal#hreal->hreal#hreal) ((p1:hreal),(p2:hreal)) treal_mul
          ((p1:hreal),(p2:hreal)) treal_eq
          (treal_of_num:num->hreal#hreal) 1 [40]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:hreal"; parse_term "y:hreal"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),40;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the operations respect the equivalence relation.                *)
(* ------------------------------------------------------------------------- *)

let TREAL_OF_NUM_WELLDEF = Miz3_inline.prove
 (`!m n. (m = n) ==> (treal_of_num m) treal_eq (treal_of_num n)`,
  ("@binding:realax.ml:1594:4:TREAL_OF_NUM_WELLDEF:0", {miz|!(m:num) (n:num).
    (m:num) = (n:num)
    ==> (treal_of_num:num->hreal#hreal) (m:num) treal_eq
        (treal_of_num:num->hreal#hreal) (n:num) [1]
proof
  let m n be num;
  (treal_of_num:num->hreal#hreal) (n:num) treal_eq
  (treal_of_num:num->hreal#hreal) (n:num) [2]
    by MATCH_ACCEPT_TAC TREAL_EQ_REFL;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),2;
|miz}));;

let TREAL_NEG_WELLDEF = Miz3_inline.prove
 (`!x1 x2. x1 treal_eq x2 ==> (treal_neg x1) treal_eq (treal_neg x2)`,
  ("@binding:realax.ml:1599:4:TREAL_NEG_WELLDEF:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal)
    ==> (treal_neg:hreal#hreal->hreal#hreal) (x1:hreal#hreal) treal_eq
        (treal_neg:hreal#hreal->hreal#hreal) (x2:hreal#hreal) [1]
proof
  !(p2:hreal) (p1':hreal) (p2':hreal) (p1:hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal) =
          (hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal) [2]
  proof
    let p2 p1' p2' p1 be hreal;
    assume (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
           (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal) [3];
    (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal) =
    (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),3,4;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal) =
          (hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_neg; treal_eq]),5;
|miz}));;

let TREAL_ADD_WELLDEFR = Miz3_inline.prove
 (`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_add y) treal_eq (x2 treal_add y)`,
  ("@binding:realax.ml:1604:4:TREAL_ADD_WELLDEFR:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal) (y:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal)
    ==> (x1:hreal#hreal) treal_add (y:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_add (y:hreal#hreal) [1]
proof
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal).
      (hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal) =
      (hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal)
      ==> (hreal_add:hreal->hreal->hreal) (p2':hreal)
          ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p1'':hreal)) =
          (hreal_add:hreal->hreal->hreal) (p2:hreal)
          ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p1'':hreal)) [2]
    by REWRITE_TAC [HREAL_EQ_ADD_RCANCEL; HREAL_ADD_ASSOC];
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
          (p2':hreal) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p1'':hreal))
          (p2:hreal) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),2;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) (p2'':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
          ((hreal_add:hreal->hreal->hreal) (p2':hreal) (p2'':hreal)) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p1'':hreal))
          ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p2'':hreal)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_EQ_ADD_RCANCEL; HREAL_ADD_ASSOC]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_add; treal_eq]),4;
|miz}));;

let TREAL_ADD_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_add y1) treal_eq (x2 treal_add y2)`,
  ("@binding:realax.ml:1611:4:TREAL_ADD_WELLDEF:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal) (y1:hreal#hreal) 
    (y2:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
    (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
    ==> (x1:hreal#hreal) treal_add (y1:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_add (y2:hreal#hreal) [1]
proof
  !(x1:hreal#hreal) (y1:hreal#hreal) (x2:hreal#hreal) 
      (y2:hreal#hreal).
      (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
      (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
      ==> (x1:hreal#hreal) treal_add (y1:hreal#hreal) treal_eq
          (x2:hreal#hreal) treal_add (y2:hreal#hreal) [2]
  proof
    let x1 y1 x2 y2 be hreal#hreal;
    assume (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
           (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [3];
    (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (y1:hreal#hreal) treal_add (x1:hreal#hreal) treal_eq
    (y2:hreal#hreal) treal_add (x1:hreal#hreal) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_ADD_WELLDEFR),3,4;
    (x1:hreal#hreal) treal_add (y1:hreal#hreal) treal_eq
    (x1:hreal#hreal) treal_add (y2:hreal#hreal) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TREAL_ADD_SYM_EQ]),3,5;
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (x1:hreal#hreal) treal_add (y2:hreal#hreal) treal_eq
    (x2:hreal#hreal) treal_add (y2:hreal#hreal) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_ADD_WELLDEFR),3,7;
    (x1:hreal#hreal) treal_add (y1:hreal#hreal) treal_eq
    (x1:hreal#hreal) treal_add (y2:hreal#hreal) /\
    (x1:hreal#hreal) treal_add (y2:hreal#hreal) treal_eq
    (x2:hreal#hreal) treal_add (y2:hreal#hreal) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,6,8;
    ?(y:hreal#hreal).
        (x1:hreal#hreal) treal_add (y1:hreal#hreal) treal_eq
        (y:hreal#hreal) /\
        (y:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_add (y2:hreal#hreal) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x1 treal_add y2")),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_EQ_TRANS),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let TREAL_MUL_WELLDEFR = Miz3_inline.prove
 (`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_mul y) treal_eq (x2 treal_mul y)`,
  ("@binding:realax.ml:1619:4:TREAL_MUL_WELLDEFR:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal) (y:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal)
    ==> (x1:hreal#hreal) treal_mul (y:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_mul (y:hreal#hreal) [1]
proof
  !(p1':hreal) (p2':hreal) (p1:hreal) (p2'':hreal) (p2:hreal) 
      (p1'':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p1'':hreal))) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p1'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1'':hreal))) [2]
  proof
    let p1' p2' p1 p2'' p2 p1'' be hreal;
    (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
    (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
    ==> (hreal_add:hreal->hreal->hreal)
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
        (p1'':hreal))
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal))
        (p2'':hreal)) =
        (hreal_add:hreal->hreal->hreal)
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
        (p1'':hreal))
        ((hreal_mul:hreal->hreal->hreal)
         ((hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal))
        (p2'':hreal)) [3]
    proof
      assume (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
             (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal) [4];
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
      (p2'':hreal) =
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
      (p2'':hreal) [5] by REFL_TAC;
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
      (p2'':hreal) =
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal))
      (p2'':hreal) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM SUBST1_TAC),4,5;
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal))
      (p2'':hreal) =
      (hreal_mul:hreal->hreal->hreal)
      ((hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal))
      (p2'':hreal) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [HREAL_ADD_SYM]),4,6;
      (hreal_add:hreal->hreal->hreal)
      ((hreal_mul:hreal->hreal->hreal)
       ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
      (p1'':hreal))
      ((hreal_mul:hreal->hreal->hreal)
       ((hreal_add:hreal->hreal->hreal) (p2:hreal) (p1':hreal))
      (p2'':hreal)) =
      (hreal_add:hreal->hreal->hreal)
      ((hreal_mul:hreal->hreal->hreal)
       ((hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal))
      (p1'':hreal))
      ((hreal_mul:hreal->hreal->hreal)
       ((hreal_add:hreal->hreal->hreal) (p2':hreal) (p1:hreal))
      (p2'':hreal)) [8] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,8;
    (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
    (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
    ==> (hreal_add:hreal->hreal->hreal)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p1'':hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2'':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))) =
        (hreal_add:hreal->hreal->hreal)
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p1'':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1'':hreal)))
        ((hreal_add:hreal->hreal->hreal)
         ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p2'':hreal))
        ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HREAL_ADD_RDISTRIB]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [AC HREAL_ADD_AC
     (parse_term
        "(hreal_add:hreal->hreal->hreal)\n((hreal_add:hreal->hreal->hreal) (a:hreal) (b:hreal))\n((hreal_add:hreal->hreal->hreal) (c:hreal) (d:hreal)) =\n(hreal_add:hreal->hreal->hreal)\n((hreal_add:hreal->hreal->hreal) (a:hreal) (d:hreal))\n((hreal_add:hreal->hreal->hreal) (b:hreal) (c:hreal))")]),9;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal) (p1'':hreal) 
      (p2'':hreal).
      (hreal_add:hreal->hreal->hreal) (p1:hreal) (p2':hreal) =
      (hreal_add:hreal->hreal->hreal) (p1':hreal) (p2:hreal)
      ==> (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p1'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p2'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p1'':hreal))) =
          (hreal_add:hreal->hreal->hreal)
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1':hreal) (p1'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2':hreal) (p2'':hreal)))
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_mul:hreal->hreal->hreal) (p1:hreal) (p2'':hreal))
          ((hreal_mul:hreal->hreal->hreal) (p2:hreal) (p1'':hreal))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; treal_mul; treal_eq]),10;
|miz}));;

let TREAL_MUL_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_mul y1) treal_eq (x2 treal_mul y2)`,
  ("@binding:realax.ml:1628:4:TREAL_MUL_WELLDEF:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal) (y1:hreal#hreal) 
    (y2:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
    (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
    ==> (x1:hreal#hreal) treal_mul (y1:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_mul (y2:hreal#hreal) [1]
proof
  !(x1:hreal#hreal) (y1:hreal#hreal) (x2:hreal#hreal) 
      (y2:hreal#hreal).
      (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
      (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
      ==> (x1:hreal#hreal) treal_mul (y1:hreal#hreal) treal_eq
          (x2:hreal#hreal) treal_mul (y2:hreal#hreal) [2]
  proof
    let x1 y1 x2 y2 be hreal#hreal;
    assume (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
           (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [3];
    (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (y1:hreal#hreal) treal_mul (x1:hreal#hreal) treal_eq
    (y2:hreal#hreal) treal_mul (x1:hreal#hreal) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_MUL_WELLDEFR),3,4;
    (x1:hreal#hreal) treal_mul (y1:hreal#hreal) treal_eq
    (x1:hreal#hreal) treal_mul (y2:hreal#hreal) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TREAL_MUL_SYM_EQ]),3,5;
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (x1:hreal#hreal) treal_mul (y2:hreal#hreal) treal_eq
    (x2:hreal#hreal) treal_mul (y2:hreal#hreal) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_MUL_WELLDEFR),3,7;
    (x1:hreal#hreal) treal_mul (y1:hreal#hreal) treal_eq
    (x1:hreal#hreal) treal_mul (y2:hreal#hreal) /\
    (x1:hreal#hreal) treal_mul (y2:hreal#hreal) treal_eq
    (x2:hreal#hreal) treal_mul (y2:hreal#hreal) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,6,8;
    ?(y:hreal#hreal).
        (x1:hreal#hreal) treal_mul (y1:hreal#hreal) treal_eq
        (y:hreal#hreal) /\
        (y:hreal#hreal) treal_eq
        (x2:hreal#hreal) treal_mul (y2:hreal#hreal) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x1 treal_mul y2")),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TREAL_EQ_TRANS),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let TREAL_EQ_IMP_LE = Miz3_inline.prove
 (`!x y. x treal_eq y ==> x treal_le y`,
  ("@binding:realax.ml:1636:4:TREAL_EQ_IMP_LE:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_eq (y:hreal#hreal)
    ==> (x:hreal#hreal) treal_le (y:hreal#hreal) [1] by SIMP_TAC [FORALL_PAIR_THM; treal_eq; treal_le; HREAL_LE_REFL];
|miz}));;

let TREAL_LE_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_le y1 <=> x2 treal_le y2)`,
  ("@binding:realax.ml:1640:4:TREAL_LE_WELLDEF:0", {miz|!(x1:hreal#hreal) (x2:hreal#hreal) (y1:hreal#hreal) (y2:hreal#hreal).
    (x1:hreal#hreal) treal_eq (x2:hreal#hreal) /\
    (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
    ==> ((x1:hreal#hreal) treal_le (y1:hreal#hreal)) =
        ((x2:hreal#hreal) treal_le (y2:hreal#hreal)) [1]
proof
  !(y1:hreal#hreal) (x1:hreal#hreal) (x2:hreal#hreal) (y2:hreal#hreal).
      (x1:hreal#hreal) treal_le (y1:hreal#hreal)
      ==> (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
      ==> (x1:hreal#hreal) treal_eq (x2:hreal#hreal)
      ==> (x2:hreal#hreal) treal_le (y2:hreal#hreal) [2]
  proof
    let y1 x1 x2 y2 be hreal#hreal;
    assume (x1:hreal#hreal) treal_le (y1:hreal#hreal) [3];
    assume (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [4];
    assume (x1:hreal#hreal) treal_eq (x2:hreal#hreal) [5];
    (x2:hreal#hreal) treal_eq (x1:hreal#hreal) [6]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TREAL_EQ_SYM]),5,4,3,5;
    (x2:hreal#hreal) treal_le (x1:hreal#hreal) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_EQ_IMP_LE),5,4,3,6;
    (x2:hreal#hreal) treal_le (x1:hreal#hreal) /\
    (x1:hreal#hreal) treal_le (y1:hreal#hreal) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
    ?(y:hreal#hreal).
        (x2:hreal#hreal) treal_le (y:hreal#hreal) /\
        (y:hreal#hreal) treal_le (y1:hreal#hreal) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x1:hreal#hreal")),5,4,3,8;
    (x2:hreal#hreal) treal_le (y1:hreal#hreal) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_LE_TRANS),5,4,3,9;
    (y1:hreal#hreal) treal_le (y2:hreal#hreal) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_EQ_IMP_LE),5,4,3,4;
    (x2:hreal#hreal) treal_le (y1:hreal#hreal) /\
    (y1:hreal#hreal) treal_le (y2:hreal#hreal) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,10,11;
    ?(y:hreal#hreal).
        (x2:hreal#hreal) treal_le (y:hreal#hreal) /\
        (y:hreal#hreal) treal_le (y2:hreal#hreal) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "y1:hreal#hreal")),5,4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_LE_TRANS),5,4,3,13;
  !(y2:hreal#hreal) (x2:hreal#hreal) (x1:hreal#hreal) (y1:hreal#hreal).
      (x2:hreal#hreal) treal_le (y2:hreal#hreal)
      ==> (y1:hreal#hreal) treal_eq (y2:hreal#hreal)
      ==> (x1:hreal#hreal) treal_eq (x2:hreal#hreal)
      ==> (x1:hreal#hreal) treal_le (y1:hreal#hreal) [14]
  proof
    let y2 x2 x1 y1 be hreal#hreal;
    assume (x2:hreal#hreal) treal_le (y2:hreal#hreal) [15];
    assume (y1:hreal#hreal) treal_eq (y2:hreal#hreal) [16];
    assume (x1:hreal#hreal) treal_eq (x2:hreal#hreal) [17];
    (x1:hreal#hreal) treal_le (x2:hreal#hreal) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_EQ_IMP_LE),17,16,15,17;
    (x1:hreal#hreal) treal_le (x2:hreal#hreal) /\
    (x2:hreal#hreal) treal_le (y2:hreal#hreal) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,18;
    ?(y:hreal#hreal).
        (x1:hreal#hreal) treal_le (y:hreal#hreal) /\
        (y:hreal#hreal) treal_le (y2:hreal#hreal) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x2:hreal#hreal")),17,16,15,19;
    (x1:hreal#hreal) treal_le (y2:hreal#hreal) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_LE_TRANS),17,16,15,20;
    (y2:hreal#hreal) treal_eq (y1:hreal#hreal) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TREAL_EQ_SYM]),17,16,15,16;
    (y2:hreal#hreal) treal_le (y1:hreal#hreal) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_EQ_IMP_LE),17,16,15,22;
    (x1:hreal#hreal) treal_le (y2:hreal#hreal) /\
    (y2:hreal#hreal) treal_le (y1:hreal#hreal) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),17,16,15,21,23;
    ?(y:hreal#hreal).
        (x1:hreal#hreal) treal_le (y:hreal#hreal) /\
        (y:hreal#hreal) treal_le (y1:hreal#hreal) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "y2:hreal#hreal")),17,16,15,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TREAL_LE_TRANS),17,16,15,25;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ STRIP_TAC EQ_TAC)),2,14;
|miz}));;

let TREAL_INV_WELLDEF = Miz3_inline.prove
 (`!x y. x treal_eq y ==> (treal_inv x) treal_eq (treal_inv y)`,
  ("@binding:realax.ml:1657:4:TREAL_INV_WELLDEF:0", {miz|!(x:hreal#hreal) (y:hreal#hreal).
    (x:hreal#hreal) treal_eq (y:hreal#hreal)
    ==> (treal_inv:hreal#hreal->hreal#hreal) (x:hreal#hreal) treal_eq
        (treal_inv:hreal#hreal->hreal#hreal) (y:hreal#hreal) [1]
proof
  !(x1:hreal) (x2:hreal) (y1:hreal) (y2:hreal).
      (x1:hreal),(x2:hreal) treal_eq (y1:hreal),(y2:hreal)
      ==> (treal_inv:hreal#hreal->hreal#hreal) ((x1:hreal),(x2:hreal)) treal_eq
          (treal_inv:hreal#hreal->hreal#hreal) ((y1:hreal),(y2:hreal)) [2]
  proof
    let x1 x2 y1 y2 be hreal;
    (x1:hreal) = (x2:hreal)
    ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
    ==> (if (x1:hreal) = (x2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        (d:hreal))) treal_eq
        (if (y1:hreal) = (y2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y1:hreal)
                        (d:hreal))) [3]
    proof
      assume (x1:hreal) = (x2:hreal) [4];
      (y1:hreal) = (y2:hreal)
      ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
          (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
      ==> (if (x1:hreal) = (x2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal))) treal_eq
          (if (y1:hreal) = (y2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y1:hreal)
                          (d:hreal))) [5]
      proof
        assume (y1:hreal) = (y2:hreal) [6];
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y2:hreal) (x2:hreal)
        ==> (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 treal_eq
            (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [TREAL_EQ_REFL]),4,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,7;
      ~((y1:hreal) = (y2:hreal))
      ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
          (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
      ==> (if (x1:hreal) = (x2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal))) treal_eq
          (if (y1:hreal) = (y2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y1:hreal)
                          (d:hreal))) [8]
      proof
        assume ~((y1:hreal) = (y2:hreal)) [9];
        (y2:hreal) = (y1:hreal)
        ==> (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [10]
        proof
          assume (y2:hreal) = (y1:hreal) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(@(d:hreal). (x:hreal) = (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =\\n(hreal_of_num:num->hreal) 0\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ (MATCH_MP_TAC SELECT_UNIQUE) BETA_TAC) GEN_TAC)\n               (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_RID]))\n            (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL]))\n         (MATCH_ACCEPT_TAC EQ_SYM_EQ))) in\nASM_REWRITE_TAC [HREAL_LE_REFL; lemma; HREAL_INV_0; TREAL_EQ_REFL]"),4,9,11;
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)
        ==> (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; HREAL_EQ_ADD_RCANCEL]),4,9,10;
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
        ==> (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [HREAL_ADD_SYM]))),4,9,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y1 :hreal = y2")),4,5,8;
    ~((x1:hreal) = (x2:hreal))
    ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
    ==> (if (x1:hreal) = (x2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        (d:hreal))) treal_eq
        (if (y1:hreal) = (y2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y1:hreal)
                        (d:hreal))) [14]
    proof
      assume ~((x1:hreal) = (x2:hreal)) [15];
      (y1:hreal) = (y2:hreal)
      ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
          (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
      ==> (if (x1:hreal) = (x2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal))) treal_eq
          (if (y1:hreal) = (y2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y1:hreal)
                          (d:hreal))) [16]
      proof
        assume (y1:hreal) = (y2:hreal) [17];
        (x1:hreal) = (x2:hreal)
        ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))) treal_eq
            (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 [18]
        proof
          assume (x1:hreal) = (x2:hreal) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(@(d:hreal). (x:hreal) = (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =\\n(hreal_of_num:num->hreal) 0\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ (MATCH_MP_TAC SELECT_UNIQUE) BETA_TAC) GEN_TAC)\n               (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_RID]))\n            (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL]))\n         (MATCH_ACCEPT_TAC EQ_SYM_EQ))) in\nASM_REWRITE_TAC [HREAL_LE_REFL; lemma; HREAL_INV_0; TREAL_EQ_REFL]"),15,17,19;
        (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y2:hreal)
        ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))) treal_eq
            (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; HREAL_EQ_ADD_RCANCEL]),15,17,18;
        (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y2:hreal) (x2:hreal)
        ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))) treal_eq
            (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0 [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [HREAL_ADD_SYM]))),15,17,20;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,17,21;
      ~((y1:hreal) = (y2:hreal))
      ==> (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
          (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
      ==> (if (x1:hreal) = (x2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal))) treal_eq
          (if (y1:hreal) = (y2:hreal)
           then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
           else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                then (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y2:hreal)
                          (d:hreal)),
                     (hreal_of_num:num->hreal) 0
                else (hreal_of_num:num->hreal) 0,
                     (hreal_inv:hreal->hreal)
                     (@(d:hreal).
                          (y2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (y1:hreal)
                          (d:hreal))) [22]
      proof
        assume ~((y1:hreal) = (y2:hreal)) [23];
        (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)
        ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))) treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [24]
        proof
          assume (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal) [25];
          (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
          ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
               then (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (x1:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x2:hreal)
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0
               else (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (x2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal))) treal_eq
              (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
               then (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y1:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y2:hreal)
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0
               else (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y1:hreal)
                         (d:hreal))) [26]
          proof
            assume (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal) [27];
            (hreal_add:hreal->hreal->hreal) (x2:hreal)
            (@(d:hreal).
                 (x1:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x2:hreal) (d:hreal)) =
            (x1:hreal)
            ==> (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (x1:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x2:hreal)
                     (d:hreal)),
                (hreal_of_num:num->hreal) 0 treal_eq
                (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                 then (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y2:hreal)
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0
                 else (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y2:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y1:hreal)
                           (d:hreal))) [28]
            proof
              assume (hreal_add:hreal->hreal->hreal) (x2:hreal)
                     (@(d:hreal).
                          (x1:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x2:hreal)
                          (d:hreal)) =
                     (x1:hreal) [29];
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (@(d':hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d':hreal)) =
                   (d:hreal)),
              (hreal_of_num:num->hreal) 0 treal_eq
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (hreal_add:hreal->hreal->hreal) (y2:hreal)
                   (@(d':hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d':hreal)) =
                   (hreal_add:hreal->hreal->hreal) (y2:hreal) (d:hreal)),
              (hreal_of_num:num->hreal) 0 [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; TREAL_EQ_REFL]),15,23,27,29;
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (@(d':hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d':hreal)) =
                   (d:hreal)),
              (hreal_of_num:num->hreal) 0 treal_eq
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (hreal_add:hreal->hreal->hreal)
                   (@(d':hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d':hreal))
                   (y2:hreal) =
                   (hreal_add:hreal->hreal->hreal) (y2:hreal) (d:hreal)),
              (hreal_of_num:num->hreal) 0 [31] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC
  ((o) ((o) ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) BINDER_CONV) LAND_CONV)
  [HREAL_ADD_SYM]),15,23,27,29,30;
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (@(d':hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d':hreal)) =
                   (d:hreal)),
              (hreal_of_num:num->hreal) 0 treal_eq
              (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                  ((hreal_add:hreal->hreal->hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal))
                  (y2:hreal))
               then (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (hreal_add:hreal->hreal->hreal)
                         (@(d':hreal).
                              (x1:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x2:hreal)
                              (d':hreal))
                         (y2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y2:hreal)
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0
               else (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y2:hreal) =
                         (hreal_add:hreal->hreal->hreal)
                         ((hreal_add:hreal->hreal->hreal)
                          (@(d':hreal).
                               (x1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (x2:hreal)
                               (d':hreal))
                         (y2:hreal))
                         (d:hreal))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [HREAL_ADD_SYM] HREAL_LE_ADD]),15,23,27,29,31;
              (hreal_add:hreal->hreal->hreal)
              (@(d:hreal).
                   (x1:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x2:hreal) (d:hreal))
              (y2:hreal) =
              (y1:hreal)
              ==> (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (@(d':hreal).
                            (x1:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x2:hreal)
                            (d':hreal)) =
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0 treal_eq
                  (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                      (y1:hreal)
                   then (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y2:hreal)
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0
                   else (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y2:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y1:hreal)
                             (d:hreal))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),15,23,27,29,32;
              (hreal_add:hreal->hreal->hreal)
              ((hreal_add:hreal->hreal->hreal) (x2:hreal)
              (@(d:hreal).
                   (x1:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x2:hreal) (d:hreal)))
              (y2:hreal) =
              (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)
              ==> (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (@(d':hreal).
                            (x1:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x2:hreal)
                            (d':hreal)) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0 treal_eq
                  (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                      (y1:hreal)
                   then (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y2:hreal)
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0
                   else (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y2:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y1:hreal)
                             (d:hreal))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; GSYM HREAL_ADD_ASSOC]),15,23,27,29,33;
              (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
              (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)
              ==> (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0 treal_eq
                  (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                      (y1:hreal)
                   then (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y2:hreal)
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0
                   else (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y2:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y1:hreal)
                             (d:hreal))) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),15,23,27,29,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =\n(hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)")),15,23,25,27,29,35;
            (hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x1:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x2:hreal) (d:hreal)),
            (hreal_of_num:num->hreal) 0 treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) ASSUME_TAC SYM) SELECT_RULE) (MATCH_MP HREAL_LE_EXISTS))),15,23,25,27,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,23,25,27,36;
          ~(hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
          ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
               then (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (x1:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x2:hreal)
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0
               else (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (x2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal))) treal_eq
              (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
               then (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y1:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y2:hreal)
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0
               else (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y1:hreal)
                         (d:hreal))) [37]
          proof
            assume ~(hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal) [38];
            (hreal_le:hreal->hreal->bool) (x1:hreal) (x2:hreal)
            ==> (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (x2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x1:hreal)
                     (d:hreal)) treal_eq
                (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                 then (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y2:hreal)
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0
                 else (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y2:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y1:hreal)
                           (d:hreal))) [39]
            proof
              assume (hreal_le:hreal->hreal->bool) (x1:hreal)
                     (x2:hreal) [40];
              (hreal_add:hreal->hreal->hreal) (x1:hreal)
              (@(d:hreal).
                   (x2:hreal) =
                   (hreal_add:hreal->hreal->hreal) (x1:hreal) (d:hreal)) =
              (x2:hreal)
              ==> (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal)) treal_eq
                  (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                      (y1:hreal)
                   then (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y2:hreal)
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0
                   else (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y2:hreal) =
                             (hreal_add:hreal->hreal->hreal) (y1:hreal)
                             (d:hreal))) [41]
              proof
                assume (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (@(d:hreal).
                            (x2:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x1:hreal)
                            (d:hreal)) =
                       (x2:hreal) [42];
                (hreal_le:hreal->hreal->bool)
                ((hreal_add:hreal->hreal->hreal)
                 (@(d:hreal).
                      (x2:hreal) =
                      (hreal_add:hreal->hreal->hreal) (x1:hreal)
                      (d:hreal))
                (y1:hreal))
                (y1:hreal)
                ==> (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (@(d':hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d':hreal)) =
                         (d:hreal)) treal_eq
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y1:hreal) =
                         (hreal_add:hreal->hreal->hreal)
                         ((hreal_add:hreal->hreal->hreal)
                          (@(d':hreal).
                               (x2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (x1:hreal)
                               (d':hreal))
                         (y1:hreal))
                         (d:hreal)),
                    (hreal_of_num:num->hreal) 0 [43]
                proof
                  assume (hreal_le:hreal->hreal->bool)
                         ((hreal_add:hreal->hreal->hreal)
                          (@(d:hreal).
                               (x2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (x1:hreal)
                               (d:hreal))
                         (y1:hreal))
                         (y1:hreal) [44];
                  (hreal_le:hreal->hreal->bool)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))
                  ((hreal_of_num:num->hreal) 0)
                  ==> (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (@(d':hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d':hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d':hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d':hreal))
                           (y1:hreal))
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0 [45]
                  proof
                    assume (hreal_le:hreal->hreal->bool)
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal))
                           ((hreal_of_num:num->hreal) 0) [46];
                    (hreal_le:hreal->hreal->bool)
                    ((hreal_of_num:num->hreal) 0)
                    ((hreal_add:hreal->hreal->hreal)
                     ((hreal_of_num:num->hreal) 0)
                    (@(d:hreal).
                         (hreal_le:hreal->hreal->bool) (x2:hreal)
                         ((hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) /\
                         (hreal_le:hreal->hreal->bool)
                         ((hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal))
                         (x2:hreal))) [47]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [HREAL_LE_ADD]),15,23,38,40,42,46;
                    (hreal_le:hreal->hreal->bool)
                    ((hreal_of_num:num->hreal) 0)
                    (@(d:hreal).
                         (hreal_le:hreal->hreal->bool) (x2:hreal)
                         ((hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) /\
                         (hreal_le:hreal->hreal->bool)
                         ((hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal))
                         (x2:hreal)) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM HREAL_ADD_LID]),15,23,38,40,42,46,47;
                    (@(d:hreal).
                         (x2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) =
                    (hreal_of_num:num->hreal) 0 [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM HREAL_LE_ANTISYM]),15,23,38,40,42,46,48;
                    (hreal_le:hreal->hreal->bool)
                    ((hreal_of_num:num->hreal) 0)
                    ((hreal_of_num:num->hreal) 0)
                    ==> (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        ((hreal_of_num:num->hreal) 0) =
                        (x2:hreal)
                    ==> (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (hreal_of_num:num->hreal) 0 = (d:hreal)) treal_eq
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal)
                             ((hreal_add:hreal->hreal->hreal)
                              ((hreal_of_num:num->hreal) 0)
                             (y1:hreal))
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0 [50]
                    proof
                      assume (hreal_le:hreal->hreal->bool)
                             ((hreal_of_num:num->hreal) 0)
                             ((hreal_of_num:num->hreal) 0) [51];
                      assume (hreal_add:hreal->hreal->hreal) (x1:hreal)
                             ((hreal_of_num:num->hreal) 0) =
                             (x2:hreal) [52];
                      (hreal_add:hreal->hreal->hreal) (x1:hreal)
                      ((hreal_of_num:num->hreal) 0) =
                      (x2:hreal)
                      ==> (hreal_of_num:num->hreal) 0,
                          (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (hreal_of_num:num->hreal) 0 = (d:hreal)) treal_eq
                          (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               ((hreal_add:hreal->hreal->hreal)
                                ((hreal_of_num:num->hreal) 0)
                               (y1:hreal))
                               (d:hreal)),
                          (hreal_of_num:num->hreal) 0 [53]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HREAL_ADD_RID]),15,23,38,40,51;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(hreal_add:hreal->hreal->hreal) (x1:hreal) ((hreal_of_num:num->hreal) 0) =\n(x2:hreal)")),15,23,38,40,52,51,53;
                    (@(d:hreal).
                         (x2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) =
                    (hreal_of_num:num->hreal) 0
                    ==> (hreal_of_num:num->hreal) 0,
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (@(d':hreal).
                                  (x2:hreal) =
                                  (hreal_add:hreal->hreal->hreal)
                                  (x1:hreal)
                                  (d':hreal)) =
                             (d:hreal)) treal_eq
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal)
                             ((hreal_add:hreal->hreal->hreal)
                              (@(d':hreal).
                                   (x2:hreal) =
                                   (hreal_add:hreal->hreal->hreal)
                                   (x1:hreal)
                                   (d':hreal))
                             (y1:hreal))
                             (d:hreal)),
                        (hreal_of_num:num->hreal) 0 [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),15,23,38,40,42,46,50;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(@(d:hreal).\n     (x2:hreal) = (hreal_add:hreal->hreal->hreal) (x1:hreal) (d:hreal)) =\n(hreal_of_num:num->hreal) 0")
  MP_TAC),15,23,38,40,42,46,49,54;
                  (hreal_le:hreal->hreal->bool)
                  ((hreal_add:hreal->hreal->hreal)
                   (@(d:hreal).
                        (x2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        (d:hreal))
                  (y1:hreal))
                  ((hreal_add:hreal->hreal->hreal)
                   ((hreal_of_num:num->hreal) 0)
                  (y1:hreal))
                  ==> (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (@(d':hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d':hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d':hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d':hreal))
                           (y1:hreal))
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0 [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [HREAL_ADD_SYM] HREAL_LE_ADD_LCANCEL]),15,23,38,40,42,45;
                  (hreal_le:hreal->hreal->bool)
                  ((hreal_add:hreal->hreal->hreal)
                   (@(d:hreal).
                        (x2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        (d:hreal))
                  (y1:hreal))
                  (y1:hreal)
                  ==> (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (@(d':hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d':hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d':hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d':hreal))
                           (y1:hreal))
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0 [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM HREAL_ADD_LID]),15,23,38,40,42,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(hreal_le:hreal->hreal->bool)\n((hreal_add:hreal->hreal->hreal)\n (@(d:hreal).\n      (x2:hreal) = (hreal_add:hreal->hreal->hreal) (x1:hreal) (d:hreal))\n(y1:hreal))\n(y1:hreal)")),15,23,38,40,42,44,56;
                ~(hreal_le:hreal->hreal->bool)
                 ((hreal_add:hreal->hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))
                 (y1:hreal))
                 (y1:hreal)
                ==> (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (@(d':hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d':hreal)) =
                         (d:hreal)) treal_eq
                    (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (hreal_add:hreal->hreal->hreal)
                         (@(d':hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d':hreal))
                         (y1:hreal) =
                         (hreal_add:hreal->hreal->hreal) (y1:hreal)
                         (d:hreal)) [57]
                proof
                  assume ~(hreal_le:hreal->hreal->bool)
                          ((hreal_add:hreal->hreal->hreal)
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal))
                          (y1:hreal))
                          (y1:hreal) [58];
                  (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (@(d':hreal).
                            (x2:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x1:hreal)
                            (d':hreal)) =
                       (d:hreal)) treal_eq
                  (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (@(d':hreal).
                            (x2:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x1:hreal)
                            (d':hreal)) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal)) [59]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; TREAL_EQ_REFL]),15,23,38,40,42,58;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) (funpow 3 RAND_CONV) BINDER_CONV) LAND_CONV)
  [HREAL_ADD_SYM]),15,23,38,40,42,58,59;
                (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (@(d':hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d':hreal)) =
                     (d:hreal)) treal_eq
                (if (hreal_le:hreal->hreal->bool)
                    ((hreal_add:hreal->hreal->hreal)
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal))
                    (y1:hreal))
                    (y1:hreal)
                 then (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d':hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d':hreal))
                           (y1:hreal))
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0
                 else (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (hreal_add:hreal->hreal->hreal)
                           (@(d':hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d':hreal))
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y1:hreal)
                           (d:hreal))) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),15,23,38,40,42,43,57;
                (y2:hreal) =
                (hreal_add:hreal->hreal->hreal)
                (@(d:hreal).
                     (x2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x1:hreal)
                     (d:hreal))
                (y1:hreal)
                ==> (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (@(d':hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d':hreal)) =
                         (d:hreal)) treal_eq
                    (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                        (y1:hreal)
                     then (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y2:hreal)
                               (d:hreal)),
                          (hreal_of_num:num->hreal) 0
                     else (hreal_of_num:num->hreal) 0,
                          (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y1:hreal)
                               (d:hreal))) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),15,23,38,40,42,60;
                (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
                (hreal_add:hreal->hreal->hreal)
                ((hreal_add:hreal->hreal->hreal) (x1:hreal)
                (@(d:hreal).
                     (x2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x1:hreal)
                     (d:hreal)))
                (y1:hreal)
                ==> (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (@(d':hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d':hreal)) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) treal_eq
                    (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                        (y1:hreal)
                     then (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y2:hreal)
                               (d:hreal)),
                          (hreal_of_num:num->hreal) 0
                     else (hreal_of_num:num->hreal) 0,
                          (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y1:hreal)
                               (d:hreal))) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; GSYM HREAL_ADD_ASSOC]),15,23,38,40,42,61;
                (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
                (hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)
                ==> (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (x2:hreal) =
                         (hreal_add:hreal->hreal->hreal) (x1:hreal)
                         (d:hreal)) treal_eq
                    (if (hreal_le:hreal->hreal->bool) (y2:hreal)
                        (y1:hreal)
                     then (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y2:hreal)
                               (d:hreal)),
                          (hreal_of_num:num->hreal) 0
                     else (hreal_of_num:num->hreal) 0,
                          (hreal_inv:hreal->hreal)
                          (@(d:hreal).
                               (y2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (y1:hreal)
                               (d:hreal))) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),15,23,38,40,42,62;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =\n(hreal_add:hreal->hreal->hreal) (x2:hreal) (y1:hreal)")),15,23,25,38,40,42,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) ASSUME_TAC SYM) SELECT_RULE) (MATCH_MP HREAL_LE_EXISTS))),15,23,25,38,40,41;
            (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
            ==> (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (x2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x1:hreal)
                     (d:hreal)) treal_eq
                (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
                 then (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y2:hreal)
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0
                 else (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y2:hreal) =
                           (hreal_add:hreal->hreal->hreal) (y1:hreal)
                           (d:hreal))) [64]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),15,23,25,38;
            (hreal_of_num:num->hreal) 0,
            (hreal_inv:hreal->hreal)
            (@(d:hreal).
                 (x2:hreal) =
                 (hreal_add:hreal->hreal->hreal) (x1:hreal) (d:hreal)) treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "x1:hreal"; parse_term "x2:hreal"] HREAL_LE_TOTAL)),15,23,25,38,39,64;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,23,25,38,65;
          (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
           then (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (x1:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x2:hreal)
                     (d:hreal)),
                (hreal_of_num:num->hreal) 0
           else (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (x2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (x1:hreal)
                     (d:hreal))) treal_eq
          (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
           then (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (y1:hreal) =
                     (hreal_add:hreal->hreal->hreal) (y2:hreal)
                     (d:hreal)),
                (hreal_of_num:num->hreal) 0
           else (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (y2:hreal) =
                     (hreal_add:hreal->hreal->hreal) (y1:hreal)
                     (d:hreal))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "(hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)")),15,23,25,26,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(@(d:hreal). (x:hreal) = (hreal_add:hreal->hreal->hreal) (x:hreal) (d:hreal)) =\\n(hreal_of_num:num->hreal) 0\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ (MATCH_MP_TAC SELECT_UNIQUE) BETA_TAC) GEN_TAC)\n               (GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_RID]))\n            (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL]))\n         (MATCH_ACCEPT_TAC EQ_SYM_EQ))) in\nASM_REWRITE_TAC [HREAL_LE_REFL; lemma; HREAL_INV_0; TREAL_EQ_REFL]"),15,23,25,66;
        (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
        (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
        ==> (if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (x2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (x1:hreal)
                       (d:hreal))) treal_eq
            (if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
             then (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y1:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y2:hreal)
                       (d:hreal)),
                  (hreal_of_num:num->hreal) 0
             else (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (y2:hreal) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal))) [67]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [HREAL_ADD_SYM]))),15,23,24;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,23,67;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y1 :hreal = y2")),15,16,22;
    (hreal_add:hreal->hreal->hreal) (x1:hreal) (y2:hreal) =
    (hreal_add:hreal->hreal->hreal) (y1:hreal) (x2:hreal)
    ==> (if (x1:hreal) = (x2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (x2:hreal) (x1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (x2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x1:hreal)
                        (d:hreal))) treal_eq
        (if (y1:hreal) = (y2:hreal)
         then (hreal_of_num:num->hreal) 0,(hreal_of_num:num->hreal) 0
         else if (hreal_le:hreal->hreal->bool) (y2:hreal) (y1:hreal)
              then (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y2:hreal)
                        (d:hreal)),
                   (hreal_of_num:num->hreal) 0
              else (hreal_of_num:num->hreal) 0,
                   (hreal_inv:hreal->hreal)
                   (@(d:hreal).
                        (y2:hreal) =
                        (hreal_add:hreal->hreal->hreal) (y1:hreal)
                        (d:hreal))) [68]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x1 :hreal = x2")),3,14;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [treal_eq; treal_inv]),68;
  !(p1:hreal) (p2:hreal) (p1':hreal) (p2':hreal).
      (p1:hreal),(p2:hreal) treal_eq (p1':hreal),(p2':hreal)
      ==> (treal_inv:hreal#hreal->hreal#hreal) ((p1:hreal),(p2:hreal)) treal_eq
          (treal_inv:hreal#hreal->hreal#hreal)
          ((p1':hreal),(p2':hreal)) [69] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x1:hreal";
  parse_term "x2:hreal";
  parse_term "y1:hreal";
  parse_term "y2:hreal"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM]),69;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now define the quotient type -- the reals at last!                        *)
(* ------------------------------------------------------------------------- *)

let real_tybij =
  define_quotient_type "real" ("mk_real","dest_real") `(treal_eq)`;;

let real_of_num,real_of_num_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_of_num" TREAL_OF_NUM_WELLDEF;;

let real_neg,real_neg_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_neg" TREAL_NEG_WELLDEF;;

let real_add,real_add_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_add" TREAL_ADD_WELLDEF;;

let real_mul,real_mul_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_mul" TREAL_MUL_WELLDEF;;

let real_le,real_le_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_le" TREAL_LE_WELLDEF;;

let real_inv,real_inv_th =
  lift_function (snd real_tybij) (TREAL_EQ_REFL,TREAL_EQ_TRANS)
  "real_inv" TREAL_INV_WELLDEF;;

let [REAL_ADD_SYM; REAL_ADD_ASSOC; REAL_ADD_LID; REAL_ADD_LINV;
     REAL_MUL_SYM; REAL_MUL_ASSOC; REAL_MUL_LID;
     REAL_ADD_LDISTRIB;
     REAL_LE_REFL; REAL_LE_ANTISYM; REAL_LE_TRANS; REAL_LE_TOTAL;
     REAL_LE_LADD_IMP; REAL_LE_MUL;
     REAL_INV_0; REAL_MUL_LINV;
     REAL_OF_NUM_EQ; REAL_OF_NUM_LE; REAL_OF_NUM_ADD; REAL_OF_NUM_MUL] =
  [(Miz3_inline.theorem "@binding:realax.ml:1739:5:REAL_ADD_SYM:0" {miz|!(x:real) (y:real).
    (real_add:real->real->real) (x:real) (y:real) =
    (real_add:real->real->real) (y:real) (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 0)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1739:19:REAL_ADD_ASSOC:0" {miz|!(x:real) (y:real) (z:real).
    (real_add:real->real->real) (x:real)
    ((real_add:real->real->real) (y:real) (z:real)) =
    (real_add:real->real->real)
    ((real_add:real->real->real) (x:real) (y:real))
    (z:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 1)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1739:35:REAL_ADD_LID:0" {miz|!(x:real).
    (real_add:real->real->real) ((real_of_num:num->real)0) (x:real) =
    (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 2)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1739:49:REAL_ADD_LINV:0" {miz|!(x:real).
    (real_add:real->real->real) ((real_neg:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)0 [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 3)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1740:5:REAL_MUL_SYM:0" {miz|!(x:real) (y:real).
    (real_mul:real->real->real) (x:real) (y:real) =
    (real_mul:real->real->real) (y:real) (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 4)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1740:19:REAL_MUL_ASSOC:0" {miz|!(x:real) (y:real) (z:real).
    (real_mul:real->real->real) (x:real)
    ((real_mul:real->real->real) (y:real) (z:real)) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) (x:real) (y:real))
    (z:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 5)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1740:35:REAL_MUL_LID:0" {miz|!(x:real).
    (real_mul:real->real->real) ((real_of_num:num->real)1) (x:real) =
    (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 6)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1741:5:REAL_ADD_LDISTRIB:0" {miz|!(x:real) (y:real) (z:real).
    (real_mul:real->real->real) (x:real)
    ((real_add:real->real->real) (y:real) (z:real)) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 7)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1742:5:REAL_LE_REFL:0" {miz|!(x:real). (real_le:real->real->bool) (x:real) (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 8)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1742:19:REAL_LE_ANTISYM:0" {miz|!(x:real) (y:real).
    ((real_le:real->real->bool) (x:real) (y:real) /\
     (real_le:real->real->bool) (y:real) (x:real)) =
    (x:real) =
    (y:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 9)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1742:36:REAL_LE_TRANS:0" {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (x:real) (y:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool) (x:real) (z:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 10)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1742:51:REAL_LE_TOTAL:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real) \/
    (real_le:real->real->bool) (y:real) (x:real) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 11)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1743:5:REAL_LE_LADD_IMP:0" {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real) (x:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 12)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1743:23:REAL_LE_MUL:0" {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 13)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1744:5:REAL_INV_0:0" {miz|(real_inv:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 14)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1744:17:REAL_MUL_LINV:0" {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real) ((real_inv:real->real) (x:real))
        (x:real) =
        (real_of_num:num->real)1 [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 15)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1745:5:REAL_OF_NUM_EQ:0" {miz|!(m:num) (n:num).
    ((real_of_num:num->real)(m:num) = (real_of_num:num->real)(n:num)) =
    (m:num) =
    (n:num) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 16)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1745:21:REAL_OF_NUM_LE:0" {miz|!(m:num) (n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    ((m:num) <= (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 17)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1745:37:REAL_OF_NUM_ADD:0" {miz|!(m:num) (n:num).
    (real_add:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)((m:num) + (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 18)";
|miz});(Miz3_inline.theorem "@binding:realax.ml:1745:54:REAL_OF_NUM_MUL:0" {miz|!(m:num) (n:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)((m:num) * (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map\n     (lift_theorem real_tybij (TREAL_EQ_REFL, TREAL_EQ_SYM, TREAL_EQ_TRANS)\n        [real_of_num_th;\n        real_neg_th;\n        real_add_th;\n        real_mul_th;\n        real_le_th;\n        real_inv_th])\n     [TREAL_ADD_SYM;\n     TREAL_ADD_ASSOC;\n     TREAL_ADD_LID;\n     TREAL_ADD_LINV;\n     TREAL_MUL_SYM;\n     TREAL_MUL_ASSOC;\n     TREAL_MUL_LID;\n     TREAL_ADD_LDISTRIB;\n     TREAL_LE_REFL;\n     TREAL_LE_ANTISYM;\n     TREAL_LE_TRANS;\n     TREAL_LE_TOTAL;\n     TREAL_LE_LADD_IMP;\n     TREAL_LE_MUL;\n     TREAL_INV_0;\n     TREAL_MUL_LINV;\n     TREAL_OF_NUM_EQ;\n     TREAL_OF_NUM_LE;\n     TREAL_OF_NUM_ADD;\n     TREAL_OF_NUM_MUL]) 19)";
|miz})];;

(* ------------------------------------------------------------------------- *)
(* Set up a friendly interface.                                              *)
(* ------------------------------------------------------------------------- *)

parse_as_prefix "--";;
parse_as_infix ("/",(22,"left"));;
parse_as_infix ("pow",(24,"left"));;

do_list overload_interface
 ["+",`real_add:real->real->real`; "-",`real_sub:real->real->real`;
  "*",`real_mul:real->real->real`; "/",`real_div:real->real->real`;
  "<",`real_lt:real->real->bool`; "<=",`real_le:real->real->bool`;
  ">",`real_gt:real->real->bool`; ">=",`real_ge:real->real->bool`;
  "--",`real_neg:real->real`; "pow",`real_pow:real->num->real`;
  "inv",`real_inv:real->real`; "abs",`real_abs:real->real`;
  "max",`real_max:real->real->real`; "min",`real_min:real->real->real`;
  "&",`real_of_num:num->real`];;

let prioritize_real() = prioritize_overload(mk_type("real",[]));;

(* ------------------------------------------------------------------------- *)
(* Additional definitions.                                                   *)
(* ------------------------------------------------------------------------- *)

let real_sub = new_definition
  `x - y = x + --y`;;

let real_lt = new_definition
  `x < y <=> ~(y <= x)`;;

let real_ge = new_definition
  `x >= y <=> y <= x`;;

let real_gt = new_definition
  `x > y <=> y < x`;;

let real_abs = new_definition
  `abs(x) = if &0 <= x then x else --x`;;

let real_pow = new_recursive_definition num_RECURSION
  `(x pow 0 = &1) /\
   (!n. x pow (SUC n) = x * (x pow n))`;;

let real_div = new_definition
  `x / y = x * inv(y)`;;

let real_max = new_definition
  `real_max m n = if m <= n then n else m`;;

let real_min = new_definition
  `real_min m n = if m <= n then m else n`;;

(*----------------------------------------------------------------------------*)
(* Derive the supremum property for an arbitrary bounded nonempty set         *)
(*----------------------------------------------------------------------------*)

let REAL_HREAL_LEMMA1 = Miz3_inline.prove
 (`?r:hreal->real.
       (!x. &0 <= x <=> ?y. x = r y) /\
       (!y z. y <= z <=> r y <= r z)`,
  ("@binding:realax.ml:1814:4:REAL_HREAL_LEMMA1:0", {miz|?(r:hreal->real).
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) =
         (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal))) /\
    (!(y:hreal) (z:hreal).
         (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal) =
         (real_le:real->real->bool) ((r:hreal->real) (y:hreal))
         ((r:hreal->real) (z:hreal))) [1]
proof
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) =
      (?(y:hreal).
           (x:real) =
           (mk_real:(hreal#hreal->bool)->real)
           (((treal_eq):hreal#hreal->hreal#hreal->bool)
           ((y:hreal),(hreal_of_num:num->hreal) 0))) [2]
  proof
    let x be real;
    !(p:hreal#hreal).
        (dest_real:real->hreal#hreal->bool) (x:real) =
        ((treal_eq):hreal#hreal->hreal#hreal->bool) (p:hreal#hreal)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (?(y:hreal).
                 (x:real) =
                 (mk_real:(hreal#hreal->bool)->real)
                 (((treal_eq):hreal#hreal->hreal#hreal->bool)
                 ((y:hreal),(hreal_of_num:num->hreal) 0))) [3]
    proof
      let p be hreal#hreal;
      !(d:hreal).
          ?(y:hreal).
              (mk_real:(hreal#hreal->bool)->real)
              (((treal_eq):hreal#hreal->hreal#hreal->bool)
              ((hreal_add:hreal->hreal->hreal)
               ((SND:hreal#hreal->hreal) (p:hreal#hreal))
               (d:hreal),
               (SND:hreal#hreal->hreal) (p:hreal#hreal))) =
              (mk_real:(hreal#hreal->bool)->real)
              (((treal_eq):hreal#hreal->hreal#hreal->bool)
              ((y:hreal),(hreal_of_num:num->hreal) 0)) [4]
      proof
        let d be hreal;
        !(q:hreal#hreal).
            ((hreal_add:hreal->hreal->hreal)
             ((SND:hreal#hreal->hreal) (p:hreal#hreal))
             (d:hreal),
             (SND:hreal#hreal->hreal) (p:hreal#hreal) treal_eq
             (q:hreal#hreal)) =
            ((d:hreal),(hreal_of_num:num->hreal) 0 treal_eq
             (q:hreal#hreal)) [5]
        proof
          let q be hreal#hreal;
          ((hreal_add:hreal->hreal->hreal) (d:hreal)
           ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
           (FST:hreal#hreal->hreal) (q:hreal#hreal)) =
          (hreal_add:hreal->hreal->hreal) (d:hreal)
          ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
          (hreal_add:hreal->hreal->hreal)
          ((FST:hreal#hreal->hreal) (q:hreal#hreal))
          ((hreal_of_num:num->hreal) 0) [6]
            by REWRITE_TAC [HREAL_ADD_RID];
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal)
            ((SND:hreal#hreal->hreal) (p:hreal#hreal))
           (d:hreal))
           ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
           (hreal_add:hreal->hreal->hreal)
           ((SND:hreal#hreal->hreal) (p:hreal#hreal))
           ((FST:hreal#hreal->hreal) (q:hreal#hreal))) =
          (hreal_add:hreal->hreal->hreal) (d:hreal)
          ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
          (hreal_add:hreal->hreal->hreal)
          ((FST:hreal#hreal->hreal) (q:hreal#hreal))
          ((hreal_of_num:num->hreal) 0) [7]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL]),6;
          ((hreal_add:hreal->hreal->hreal)
           ((hreal_add:hreal->hreal->hreal)
            ((SND:hreal#hreal->hreal) (p:hreal#hreal))
           (d:hreal))
           ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
           (hreal_add:hreal->hreal->hreal)
           ((FST:hreal#hreal->hreal) (q:hreal#hreal))
           ((SND:hreal#hreal->hreal) (p:hreal#hreal))) =
          (hreal_add:hreal->hreal->hreal) (d:hreal)
          ((SND:hreal#hreal->hreal) (q:hreal#hreal)) =
          (hreal_add:hreal->hreal->hreal)
          ((FST:hreal#hreal->hreal) (q:hreal#hreal))
          ((hreal_of_num:num->hreal) 0) [8]
            by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [HREAL_ADD_SYM]),7;
          ((hreal_add:hreal->hreal->hreal)
           ((SND:hreal#hreal->hreal) (p:hreal#hreal))
           (d:hreal),
           (SND:hreal#hreal->hreal) (p:hreal#hreal) treal_eq
           (FST:hreal#hreal->hreal) (q:hreal#hreal),
           (SND:hreal#hreal->hreal) (q:hreal#hreal)) =
          ((d:hreal),(hreal_of_num:num->hreal) 0 treal_eq
           (FST:hreal#hreal->hreal) (q:hreal#hreal),
           (SND:hreal#hreal->hreal) (q:hreal#hreal)) [9]
            by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [treal_eq]),8;
        qed
          by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (GSYM (ISPEC (parse_term "q:hreal#hreal") PAIR))),9;
        !(x:hreal#hreal).
            ((hreal_add:hreal->hreal->hreal)
             ((SND:hreal#hreal->hreal) (p:hreal#hreal))
             (d:hreal),
             (SND:hreal#hreal->hreal) (p:hreal#hreal) treal_eq
             (x:hreal#hreal)) =
            ((d:hreal),(hreal_of_num:num->hreal) 0 treal_eq
             (x:hreal#hreal)) [10]
          by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "q:hreal#hreal")),5;
        ((treal_eq):hreal#hreal->hreal#hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((SND:hreal#hreal->hreal) (p:hreal#hreal))
         (d:hreal),
         (SND:hreal#hreal->hreal) (p:hreal#hreal)) =
        ((treal_eq):hreal#hreal->hreal#hreal->bool)
        ((d:hreal),(hreal_of_num:num->hreal) 0) [11]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),10;
        (mk_real:(hreal#hreal->bool)->real)
        (((treal_eq):hreal#hreal->hreal#hreal->bool)
        ((hreal_add:hreal->hreal->hreal)
         ((SND:hreal#hreal->hreal) (p:hreal#hreal))
         (d:hreal),
         (SND:hreal#hreal->hreal) (p:hreal#hreal))) =
        (mk_real:(hreal#hreal->bool)->real)
        (((treal_eq):hreal#hreal->hreal#hreal->bool)
        ((d:hreal),(hreal_of_num:num->hreal) 0)) [12]
          by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),11;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "d:hreal")),12;
      (hreal_le:hreal->hreal->bool)
      ((SND:hreal#hreal->hreal) (p:hreal#hreal))
      ((FST:hreal#hreal->hreal) (p:hreal#hreal))
      ==> (?(y:hreal).
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((FST:hreal#hreal->hreal) (p:hreal#hreal),
                (SND:hreal#hreal->hreal) (p:hreal#hreal))) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [13] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:hreal") SUBST1_TAC)
     (MATCH_MP HREAL_LE_EXISTS))),4;
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      ((SND:hreal#hreal->hreal) (p:hreal#hreal)))
      ((hreal_add:hreal->hreal->hreal)
       ((FST:hreal#hreal->hreal) (p:hreal#hreal))
      ((hreal_of_num:num->hreal) 0))
      ==> (?(y:hreal).
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((FST:hreal#hreal->hreal) (p:hreal#hreal),
                (SND:hreal#hreal->hreal) (p:hreal#hreal))) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [14]
        by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID]),13;
      (treal_of_num:num->hreal#hreal) 0 treal_le
      (FST:hreal#hreal->hreal) (p:hreal#hreal),
      (SND:hreal#hreal->hreal) (p:hreal#hreal)
      ==> (?(y:hreal).
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((FST:hreal#hreal->hreal) (p:hreal#hreal),
                (SND:hreal#hreal->hreal) (p:hreal#hreal))) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [15]
        by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [treal_of_num; treal_le]),14;
      (treal_of_num:num->hreal#hreal) 0 treal_le (p:hreal#hreal)
      ==> (?(y:hreal).
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               (p:hreal#hreal)) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [16]
        by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (GSYM (ISPEC (parse_term "p:hreal#hreal") PAIR))),15;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((mk_real:(hreal#hreal->bool)->real)
      (((treal_eq):hreal#hreal->hreal#hreal->bool) (p:hreal#hreal)))
      ==> (?(y:hreal).
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               (p:hreal#hreal)) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [17]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_of_num_th; GSYM real_le_th]),16;
      (x:real) =
      (mk_real:(hreal#hreal->bool)->real)
      (((treal_eq):hreal#hreal->hreal#hreal->bool) (p:hreal#hreal))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (?(y:hreal).
               (x:real) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [18]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),17;
      (mk_real:(hreal#hreal->bool)->real)
      ((dest_real:real->hreal#hreal->bool) (x:real)) =
      (mk_real:(hreal#hreal->bool)->real)
      (((treal_eq):hreal#hreal->hreal#hreal->bool) (p:hreal#hreal))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (?(y:hreal).
               (x:real) =
               (mk_real:(hreal#hreal->bool)->real)
               (((treal_eq):hreal#hreal->hreal#hreal->bool)
               ((y:hreal),(hreal_of_num:num->hreal) 0))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fst real_tybij]),18;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "mk_real")))),19;
    (?(x':hreal#hreal).
         (dest_real:real->hreal#hreal->bool) (x:real) =
         ((treal_eq):hreal#hreal->hreal#hreal->bool) (x':hreal#hreal))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(y:hreal).
             (x:real) =
             (mk_real:(hreal#hreal->bool)->real)
             (((treal_eq):hreal#hreal->hreal#hreal->bool)
             ((y:hreal),(hreal_of_num:num->hreal) 0))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:hreal#hreal") MP_TAC)),3;
    (?(x':hreal#hreal).
         (dest_real:real->hreal#hreal->bool) (x:real) =
         ((treal_eq):hreal#hreal->hreal#hreal->bool) (x':hreal#hreal)) =
    (dest_real:real->hreal#hreal->bool)
    ((mk_real:(hreal#hreal->bool)->real)
    ((dest_real:real->hreal#hreal->bool) (x:real))) =
    (dest_real:real->hreal#hreal->bool) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(y:hreal).
             (x:real) =
             (mk_real:(hreal#hreal->bool)->real)
             (((treal_eq):hreal#hreal->hreal#hreal->bool)
             ((y:hreal),(hreal_of_num:num->hreal) 0))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fst real_tybij]),20;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(y:hreal).
             (x:real) =
             (mk_real:(hreal#hreal->bool)->real)
             (((treal_eq):hreal#hreal->hreal#hreal->bool)
             ((y:hreal),(hreal_of_num:num->hreal) 0))) [22] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (INST [((parse_term "dest_real x"), (parse_term "r:hreal#hreal->bool"))]
     (snd real_tybij))),21;
    !(y:hreal).
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((mk_real:(hreal#hreal->bool)->real)
        (((treal_eq):hreal#hreal->hreal#hreal->bool)
        ((y:hreal),(hreal_of_num:num->hreal) 0))) [23]
    proof
      let y be hreal;
      (hreal_le:hreal->hreal->bool) ((hreal_of_num:num->hreal) 0)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      (y:hreal)) [24] by REWRITE_TAC [HREAL_LE_ADD];
      (hreal_le:hreal->hreal->bool) ((hreal_of_num:num->hreal) 0)
      (y:hreal) [25]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM HREAL_ADD_LID]),24;
      (hreal_le:hreal->hreal->bool)
      ((hreal_add:hreal->hreal->hreal) ((hreal_of_num:num->hreal) 0)
      ((hreal_of_num:num->hreal) 0))
      ((hreal_add:hreal->hreal->hreal) (y:hreal)
      ((hreal_of_num:num->hreal) 0)) [26]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID]),25;
      (treal_of_num:num->hreal#hreal) 0 treal_le
      (y:hreal),(hreal_of_num:num->hreal) 0 [27]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [treal_of_num; treal_le]),26;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_of_num_th; GSYM real_le_th]),27;
    (?(y:hreal).
         (x:real) =
         (mk_real:(hreal#hreal->bool)->real)
         (((treal_eq):hreal#hreal->hreal#hreal->bool)
         ((y:hreal),(hreal_of_num:num->hreal) 0)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [28]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN SUBST1_TAC)),23;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),22,28;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) =
       (?(y:hreal).
            (x:real) =
            (mk_real:(hreal#hreal->bool)->real)
            (((treal_eq):hreal#hreal->hreal#hreal->bool)
            ((y:hreal),(hreal_of_num:num->hreal) 0)))) /\
  (!(y:hreal) (z:hreal).
       (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal) =
       ((y:hreal),(hreal_of_num:num->hreal) 0 treal_le
        (z:hreal),(hreal_of_num:num->hreal) 0)) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [treal_le; HREAL_ADD_LID; HREAL_ADD_RID]),2;
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) =
       (?(y:hreal).
            (x:real) =
            (\(y':hreal).
                 (mk_real:(hreal#hreal->bool)->real)
                 (((treal_eq):hreal#hreal->hreal#hreal->bool)
                 ((y':hreal),(hreal_of_num:num->hreal) 0)))
            (y:hreal))) /\
  (!(y:hreal) (z:hreal).
       (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal) =
       (real_le:real->real->bool)
       ((\(y':hreal).
             (mk_real:(hreal#hreal->bool)->real)
             (((treal_eq):hreal#hreal->hreal#hreal->bool)
             ((y':hreal),(hreal_of_num:num->hreal) 0)))
       (y:hreal))
       ((\(y':hreal).
             (mk_real:(hreal#hreal->bool)->real)
             (((treal_eq):hreal#hreal->hreal#hreal->bool)
             ((y':hreal),(hreal_of_num:num->hreal) 0)))
       (z:hreal))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_le_th]),29;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\y. mk_real((treal_eq)(y,hreal_of_num 0))")),30;
|miz}));;

let REAL_HREAL_LEMMA2 = Miz3_inline.prove
 (`?h r. (!x:hreal. h(r x) = x) /\
         (!x. &0 <= x ==> (r(h x) = x)) /\
         (!x:hreal. &0 <= r x) /\
         (!x y. x <= y <=> r x <= r y)`,
  ("@binding:realax.ml:1847:4:REAL_HREAL_LEMMA2:0", {miz|?(h:real->hreal) (r:hreal->real).
    (!(x:hreal).
         (h:real->hreal) ((r:hreal->real) (x:hreal)) = (x:hreal)) /\
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
         ==> (r:hreal->real) ((h:real->hreal) (x:real)) = (x:real)) /\
    (!(x:hreal).
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((r:hreal->real) (x:hreal))) /\
    (!(x:hreal) (y:hreal).
         (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
         (real_le:real->real->bool) ((r:hreal->real) (x:hreal))
         ((r:hreal->real) (y:hreal))) [1]
proof
  !(r:hreal->real).
      (!(y:hreal) (z:hreal).
           (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal) =
           (real_le:real->real->bool) ((r:hreal->real) (y:hreal))
           ((r:hreal->real) (z:hreal)))
      ==> (!(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) =
               (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal)))
      ==> (?(h:real->hreal) (r':hreal->real).
               (!(x:hreal).
                    (h:real->hreal) ((r':hreal->real) (x:hreal)) =
                    (x:hreal)) /\
               (!(x:real).
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (x:real)
                    ==> (r':hreal->real) ((h:real->hreal) (x:real)) =
                        (x:real)) /\
               (!(x:hreal).
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((r':hreal->real) (x:hreal))) /\
               (!(x:hreal) (y:hreal).
                    (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
                    (real_le:real->real->bool)
                    ((r':hreal->real) (x:hreal))
                    ((r':hreal->real) (y:hreal)))) [2]
  proof
    let r be hreal->real;
    assume !(y:hreal) (z:hreal).
               (hreal_le:hreal->hreal->bool) (y:hreal) (z:hreal) =
               (real_le:real->real->bool) ((r:hreal->real) (y:hreal))
               ((r:hreal->real) (z:hreal)) [3];
    assume !(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) =
               (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal)) [4];
    !(y:hreal) (z:hreal).
        ((r:hreal->real) (y:hreal) = (r:hreal->real) (z:hreal)) =
        (y:hreal) =
        (z:hreal) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM; GSYM HREAL_LE_ANTISYM]),4,3;
    (!(y:hreal) (z:hreal).
         ((r:hreal->real) (y:hreal) = (r:hreal->real) (z:hreal)) =
         (y:hreal) =
         (z:hreal))
    ==> (!(x:hreal).
             (@(y:hreal).
                  (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) =
             (x:hreal)) /\
        (!(x:real).
             (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal))
             ==> (r:hreal->real)
                 (@(y:hreal). (x:real) = (r:hreal->real) (y:hreal)) =
                 (x:real)) /\
        (!(x:hreal).
             ?(y:hreal).
                 (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) [6]
    proof
      assume !(y:hreal) (z:hreal).
                 ((r:hreal->real) (y:hreal) =
                  (r:hreal->real) (z:hreal)) =
                 (y:hreal) =
                 (z:hreal) [7];
      !(x:real).
          (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal))
          ==> (r:hreal->real)
              (@(y:hreal). (x:real) = (r:hreal->real) (y:hreal)) =
              (x:real) [8]
      proof
        let x be real;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (DISCH_THEN ((o) ((o) ACCEPT_TAC SYM) SELECT_RULE)),4,3,7;
      (!(x:hreal).
           (@(y:hreal).
                (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) =
           (x:hreal)) /\
      (!(x:real).
           (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal))
           ==> (r:hreal->real)
               (@(y:hreal). (x:real) = (r:hreal->real) (y:hreal)) =
               (x:real)) /\
      (!(x:hreal).
           ?(y:hreal).
               (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [GEN_REWRITE_RULE ((o) LAND_CONV BINDER_CONV) [EQ_SYM_EQ]
     (SPEC_ALL SELECT_REFL);
  GSYM EXISTS_REFL]),4,3,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,7,9;
    (!(x:hreal).
         (@(y:hreal).
              (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) =
         (x:hreal)) /\
    (!(x:real).
         (?(y:hreal). (x:real) = (r:hreal->real) (y:hreal))
         ==> (r:hreal->real)
             (@(y:hreal). (x:real) = (r:hreal->real) (y:hreal)) =
             (x:real)) /\
    (!(x:hreal).
         ?(y:hreal).
             (r:hreal->real) (x:hreal) = (r:hreal->real) (y:hreal)) [10] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!y z. ((r:hreal->real) y = r z) <=> (y = z)")
  ASSUME_TAC),4,3,5,6;
    (!(x:hreal).
         (\(x':real).
              @(y:hreal). (x':real) = (r:hreal->real) (y:hreal))
         ((r:hreal->real) (x:hreal)) =
         (x:hreal)) /\
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
         ==> (r:hreal->real)
             ((\(x':real).
                   @(y:hreal). (x':real) = (r:hreal->real) (y:hreal))
             (x:real)) =
             (x:real)) /\
    (!(x:hreal).
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((r:hreal->real) (x:hreal))) /\
    (!(x:hreal) (y:hreal).
         (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
         (real_le:real->real->bool) ((r:hreal->real) (x:hreal))
         ((r:hreal->real) (y:hreal))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [BETA_THM]),4,3,10;
    ?(r':hreal->real).
        (!(x:hreal).
             (\(x':real).
                  @(y:hreal). (x':real) = (r:hreal->real) (y:hreal))
             ((r':hreal->real) (x:hreal)) =
             (x:hreal)) /\
        (!(x:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real)
             ==> (r':hreal->real)
                 ((\(x':real).
                       @(y:hreal).
                           (x':real) = (r:hreal->real) (y:hreal))
                 (x:real)) =
                 (x:real)) /\
        (!(x:hreal).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((r':hreal->real) (x:hreal))) /\
        (!(x:hreal) (y:hreal).
             (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
             (real_le:real->real->bool) ((r':hreal->real) (x:hreal))
             ((r':hreal->real) (y:hreal))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "r:hreal->real")),4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x:real. @y:hreal. x = r y")),4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_ASSUME_TAC REAL_HREAL_LEMMA1),2;
|miz}));;

let REAL_COMPLETE_SOMEPOS = Miz3_inline.prove
 (`!P. (?x. P x /\ &0 <= x) /\
       (?M. !x. P x ==> x <= M)
       ==> ?M. (!x. P x ==> x <= M) /\
               !M'. (!x. P x ==> x <= M') ==> M <= M'`,
  ("@binding:realax.ml:1862:4:REAL_COMPLETE_SOMEPOS:0", {miz|!(P:real->bool).
    (?(x:real).
         (P:real->bool) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
    (?(M:real).
         !(x:real).
             (P:real->bool) (x:real)
             ==> (real_le:real->real->bool) (x:real) (M:real))
    ==> (?(M:real).
             (!(x:real).
                  (P:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (x:real) (M:real)) /\
             (!(M':real).
                  (!(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real))) [1]
proof
  !(M:real) (x:real) (P:real->bool).
      (!(x':real).
           (P:real->bool) (x':real)
           ==> (real_le:real->real->bool) (x':real) (M:real))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (P:real->bool) (x:real)
      ==> (?(M':real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M':real)) /\
               (!(M'':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M'':real))
                    ==> (real_le:real->real->bool) (M':real) (M'':real))) [2]
  proof
    let M x be real;
    let P be real->bool;
    assume !(x:real).
               (P:real->bool) (x:real)
               ==> (real_le:real->real->bool) (x:real) (M:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    assume (P:real->bool) (x:real) [5];
    !(h:real->hreal) (r:hreal->real).
        (!(x:hreal) (y:hreal).
             (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
             (real_le:real->real->bool) ((r:hreal->real) (x:hreal))
             ((r:hreal->real) (y:hreal)))
        ==> (!(x:hreal).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((r:hreal->real) (x:hreal)))
        ==> (!(x:real).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real)
                 ==> (r:hreal->real) ((h:real->hreal) (x:real)) =
                     (x:real))
        ==> (!(x:hreal).
                 (h:real->hreal) ((r:hreal->real) (x:hreal)) =
                 (x:hreal))
        ==> (?(M:real).
                 (!(x:real).
                      (P:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M:real)) /\
                 (!(M':real).
                      (!(x:real).
                           (P:real->bool) (x:real)
                           ==> (real_le:real->real->bool) (x:real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [6]
    proof
      let h be real->hreal;
      let r be hreal->real;
      assume !(x:hreal) (y:hreal).
                 (hreal_le:hreal->hreal->bool) (x:hreal) (y:hreal) =
                 (real_le:real->real->bool) ((r:hreal->real) (x:hreal))
                 ((r:hreal->real) (y:hreal)) [7];
      assume !(x:hreal).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((r:hreal->real) (x:hreal)) [8];
      assume !(x:real).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real)
                 ==> (r:hreal->real) ((h:real->hreal) (x:real)) =
                     (x:real) [9];
      assume !(x:hreal).
                 (h:real->hreal) ((r:hreal->real) (x:hreal)) =
                 (x:hreal) [10];
      (r:hreal->real) ((h:real->hreal) (x:real)) = (x:real) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,10,9,8,7,4;
      (P:real->bool) ((r:hreal->real) ((h:real->hreal) (x:real))) =
      (P:real->bool) (x:real) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,10,9,8,7,11;
      (P:real->bool) (x:real)
      ==> (P:real->bool) ((r:hreal->real) ((h:real->hreal) (x:real))) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),4,3,10,9,8,7,12;
      (P:real->bool) ((r:hreal->real) ((h:real->hreal) (x:real))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(P:real->bool) x")),5,4,3,10,9,8,7,13;
      ?(x:hreal). (P:real->bool) ((r:hreal->real) (x:hreal)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(h:real->hreal) x")),5,4,3,10,9,8,7,14;
      !(y:hreal).
          (P:real->bool) ((r:hreal->real) (y:hreal))
          ==> (hreal_le:hreal->hreal->bool) (y:hreal)
              ((h:real->hreal) (M:real)) [16]
      proof
        let y be hreal;
        (real_le:real->real->bool) (x:real) (M:real) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,5;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real) (M:real) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,17;
        ?(y:real).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real) /\
            (real_le:real->real->bool) (y:real) (M:real) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),5,4,3,10,9,8,7,18;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (M:real) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,10,9,8,7,19;
        (r:hreal->real) ((h:real->hreal) (M:real)) = (M:real) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,20;
        (real_le:real->real->bool) ((r:hreal->real) (y:hreal))
        ((r:hreal->real) ((h:real->hreal) (M:real))) =
        (real_le:real->real->bool) ((r:hreal->real) (y:hreal)) (M:real) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,21;
        (real_le:real->real->bool) ((r:hreal->real) (y:hreal)) (M:real)
        ==> (real_le:real->real->bool) ((r:hreal->real) (y:hreal))
            ((r:hreal->real) ((h:real->hreal) (M:real))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),5,4,3,10,9,8,7,22;
        (real_le:real->real->bool) ((r:hreal->real) (y:hreal)) (M:real)
        ==> (hreal_le:hreal->hreal->bool) (y:hreal)
            ((h:real->hreal) (M:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),5,4,3,10,9,8,7,24;
      !(x:hreal).
          (P:real->bool) ((r:hreal->real) (x:hreal))
          ==> (hreal_le:hreal->hreal->bool) (x:hreal)
              ((h:real->hreal) (M:real)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:hreal")),5,4,3,10,9,8,7,16;
      ?(M:hreal).
          !(x:hreal).
              (P:real->bool) ((r:hreal->real) (x:hreal))
              ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(h:real->hreal) M")),5,4,3,10,9,8,7,25;
      (?(x:hreal). (P:real->bool) ((r:hreal->real) (x:hreal))) /\
      (?(M:hreal).
           !(x:hreal).
               (P:real->bool) ((r:hreal->real) (x:hreal))
               ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,15,26;
      !(B:hreal).
          (!(M':hreal).
               (!(x:hreal).
                    (P:real->bool) ((r:hreal->real) (x:hreal))
                    ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                        (M':hreal))
               ==> (hreal_le:hreal->hreal->bool) (B:hreal) (M':hreal))
          ==> (!(x:hreal).
                   (P:real->bool) ((r:hreal->real) (x:hreal))
                   ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                       (B:hreal))
          ==> (?(M:real).
                   (!(x:real).
                        (P:real->bool) (x:real)
                        ==> (real_le:real->real->bool) (x:real)
                            (M:real)) /\
                   (!(M':real).
                        (!(x:real).
                             (P:real->bool) (x:real)
                             ==> (real_le:real->real->bool) (x:real)
                                 (M':real))
                        ==> (real_le:real->real->bool) (M:real)
                            (M':real))) [28]
      proof
        let B be hreal;
        assume !(M':hreal).
                   (!(x:hreal).
                        (P:real->bool) ((r:hreal->real) (x:hreal))
                        ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                            (M':hreal))
                   ==> (hreal_le:hreal->hreal->bool) (B:hreal)
                       (M':hreal) [29];
        assume !(x:hreal).
                   (P:real->bool) ((r:hreal->real) (x:hreal))
                   ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                       (B:hreal) [30];
        !(z:real).
            (P:real->bool) (z:real)
            ==> (real_le:real->real->bool) (z:real)
                ((r:hreal->real) (B:hreal)) [31]
        proof
          let z be real;
          assume (P:real->bool) (z:real) [32];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (z:real)
          ==> (real_le:real->real->bool) (z:real)
              ((r:hreal->real) (B:hreal)) [33]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (z:real) [34];
            (r:hreal->real) ((h:real->hreal) (z:real)) = (z:real) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,34,34;
            (P:real->bool) ((r:hreal->real) ((h:real->hreal) (z:real))) =
            (P:real->bool) (z:real) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,30,29,34,35;
            (P:real->bool) (z:real)
            ==> (P:real->bool)
                ((r:hreal->real) ((h:real->hreal) (z:real))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),5,4,3,10,9,8,7,30,29,34,36;
            (P:real->bool) ((r:hreal->real) ((h:real->hreal) (z:real))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(P:real->bool) z")),5,4,3,10,9,8,7,30,29,32,34,37;
            (hreal_le:hreal->hreal->bool) ((h:real->hreal) (z:real))
            (B:hreal) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,32,34,38;
            (real_le:real->real->bool)
            ((r:hreal->real) ((h:real->hreal) (z:real)))
            ((r:hreal->real) (B:hreal)) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),5,4,3,10,9,8,7,30,29,32,34,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ANTE_RES_THEN ((o) SUBST1_TAC SYM) (ASSUME (parse_term "&0 <= z"))),5,4,3,10,9,8,7,30,29,32,34,40;
          (real_le:real->real->bool) (z:real)
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) (z:real)
              ((r:hreal->real) (B:hreal)) [41]
          proof
            assume (real_le:real->real->bool) (z:real)
                   ((real_of_num:num->real)0) [42];
            (real_le:real->real->bool) (z:real)
            ((real_of_num:num->real)0) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((r:hreal->real) (B:hreal)) [43]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,32,42;
            ?(y:real).
                (real_le:real->real->bool) (z:real) (y:real) /\
                (real_le:real->real->bool) (y:real)
                ((r:hreal->real) (B:hreal)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0")),5,4,3,10,9,8,7,30,29,32,42,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,10,9,8,7,30,29,32,42,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPECL [parse_term "&0"; parse_term "z:real"] REAL_LE_TOTAL)),5,4,3,10,9,8,7,30,29,32,33,41;
        !(x:real).
            (P:real->bool) (x:real)
            ==> (real_le:real->real->bool) (x:real)
                ((r:hreal->real) (B:hreal)) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real")),5,4,3,10,9,8,7,30,29,31;
        !(C:real).
            (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_le:real->real->bool) (x:real) (C:real))
            ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
                (C:real) [47]
        proof
          let C be real;
          assume !(x:real).
                     (P:real->bool) (x:real)
                     ==> (real_le:real->real->bool) (x:real) (C:real) [48];
          (real_le:real->real->bool) (x:real) (C:real) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,48,5;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_le:real->real->bool) (x:real) (C:real) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,48,49;
          ?(y:real).
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (y:real) /\
              (real_le:real->real->bool) (y:real) (C:real) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),5,4,3,10,9,8,7,30,29,48,50;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (C:real) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,10,9,8,7,30,29,48,51;
          (r:hreal->real) ((h:real->hreal) (C:real)) = (C:real) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,48,52;
          !(x:hreal).
              (P:real->bool) ((r:hreal->real) (x:hreal))
              ==> (real_le:real->real->bool)
                  ((r:hreal->real) (x:hreal))
                  ((r:hreal->real) ((h:real->hreal) (C:real))) [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(r:hreal->real)(h C) = C")
  (fun th -> ASM_REWRITE_TAC [th])),5,4,3,10,9,8,7,30,29,48,53;
          !(x:hreal).
              (P:real->bool) ((r:hreal->real) (x:hreal))
              ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                  ((h:real->hreal) (C:real)) [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,48,54;
          (hreal_le:hreal->hreal->bool) (B:hreal)
          ((h:real->hreal) (C:real)) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,48,55;
          (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
          ((r:hreal->real) ((h:real->hreal) (C:real))) =
          (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
          (C:real) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,30,29,48,53;
          (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
          ((r:hreal->real) ((h:real->hreal) (C:real)))
          ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
              (C:real) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,10,9,8,7,30,29,48,57;
          (hreal_le:hreal->hreal->bool) (B:hreal)
          ((h:real->hreal) (C:real))
          ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
              (C:real) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,48,58;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(hreal_le:hreal->hreal->bool) (B:hreal) ((h:real->hreal) (C:real))")
  MP_TAC),5,4,3,10,9,8,7,30,29,48,56,59;
        !(M':real).
            (!(x:real).
                 (P:real->bool) (x:real)
                 ==> (real_le:real->real->bool) (x:real) (M':real))
            ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
                (M':real) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "C:real")),5,4,3,10,9,8,7,30,29,47;
        (!(x:real).
             (P:real->bool) (x:real)
             ==> (real_le:real->real->bool) (x:real)
                 ((r:hreal->real) (B:hreal))) /\
        (!(M':real).
             (!(x:real).
                  (P:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (x:real) (M':real))
             ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
                 (M':real)) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,30,29,46,61;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(r:hreal->real) B")),5,4,3,10,9,8,7,30,29,62;
      (?(M:hreal).
           (!(x:hreal).
                (P:real->bool) ((r:hreal->real) (x:hreal))
                ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal)) /\
           (!(M':hreal).
                (!(x:hreal).
                     (P:real->bool) ((r:hreal->real) (x:hreal))
                     ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                         (M':hreal))
                ==> (hreal_le:hreal->hreal->bool) (M:hreal) (M':hreal)))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [63]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:hreal") STRIP_ASSUME_TAC)),5,4,3,10,9,8,7,28;
      (?(x:hreal). (P:real->bool) ((r:hreal->real) (x:hreal))) /\
      (?(M:hreal).
           !(x:hreal).
               (P:real->bool) ((r:hreal->real) (x:hreal))
               ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal))
      ==> ((?(x:hreal). (P:real->bool) ((r:hreal->real) (x:hreal))) /\
           (?(M:hreal).
                !(x:hreal).
                    (P:real->bool) ((r:hreal->real) (x:hreal))
                    ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                        (M:hreal))
           ==> (?(M:hreal).
                    (!(x:hreal).
                         (P:real->bool) ((r:hreal->real) (x:hreal))
                         ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                             (M:hreal)) /\
                    (!(M':hreal).
                         (!(x:hreal).
                              (P:real->bool)
                              ((r:hreal->real) (x:hreal))
                              ==> (hreal_le:hreal->hreal->bool)
                                  (x:hreal)
                                  (M':hreal))
                         ==> (hreal_le:hreal->hreal->bool) (M:hreal)
                             (M':hreal))))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [64]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> a ==> (a ==> b) ==> c"))),5,4,3,10,9,8,7,63;
      ((?(x:hreal). (P:real->bool) ((r:hreal->real) (x:hreal))) /\
       (?(M:hreal).
            !(x:hreal).
                (P:real->bool) ((r:hreal->real) (x:hreal))
                ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal))
       ==> (?(M:hreal).
                (!(x:hreal).
                     (P:real->bool) ((r:hreal->real) (x:hreal))
                     ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                         (M:hreal)) /\
                (!(M':hreal).
                     (!(x:hreal).
                          (P:real->bool) ((r:hreal->real) (x:hreal))
                          ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                              (M':hreal))
                     ==> (hreal_le:hreal->hreal->bool) (M:hreal)
                         (M':hreal))))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [65]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (W ((o) ((o) (C SUBGOAL_THEN MP_TAC) (funpow 2 ((o) fst dest_imp))) snd)),5,4,3,10,9,8,7,27,64;
      ((?(x:hreal).
            (\(y:hreal). (P:real->bool) ((r:hreal->real) (y:hreal)))
            (x:hreal)) /\
       (?(M:hreal).
            !(x:hreal).
                (\(y:hreal).
                     (P:real->bool) ((r:hreal->real) (y:hreal)))
                (x:hreal)
                ==> (hreal_le:hreal->hreal->bool) (x:hreal) (M:hreal))
       ==> (?(M:hreal).
                (!(x:hreal).
                     (\(y:hreal).
                          (P:real->bool) ((r:hreal->real) (y:hreal)))
                     (x:hreal)
                     ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                         (M:hreal)) /\
                (!(M':hreal).
                     (!(x:hreal).
                          (\(y:hreal).
                               (P:real->bool)
                               ((r:hreal->real) (y:hreal)))
                          (x:hreal)
                          ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                              (M':hreal))
                     ==> (hreal_le:hreal->hreal->bool) (M:hreal)
                         (M':hreal))))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC),5,4,3,10,9,8,7,65;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "\\y:hreal. (P:real->bool)(r y)") HREAL_COMPLETE)),5,4,3,10,9,8,7,66;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_ASSUME_TAC REAL_HREAL_LEMMA2),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_COMPLETE = Miz3_inline.prove
 (`!P. (?x. P x) /\
       (?M. !x. P x ==> x <= M)
       ==> ?M. (!x. P x ==> x <= M) /\
               !M'. (!x. P x ==> x <= M') ==> M <= M'`,
  ("@binding:realax.ml:1908:4:REAL_COMPLETE:0", {miz|!(P:real->bool).
    (?(x:real). (P:real->bool) (x:real)) /\
    (?(M:real).
         !(x:real).
             (P:real->bool) (x:real)
             ==> (real_le:real->real->bool) (x:real) (M:real))
    ==> (?(M:real).
             (!(x:real).
                  (P:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (x:real) (M:real)) /\
             (!(M':real).
                  (!(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real))) [1]
proof
  !(M:real) (x:real) (P:real->bool).
      (!(x':real).
           (P:real->bool) (x':real)
           ==> (real_le:real->real->bool) (x':real) (M:real))
      ==> (P:real->bool) (x:real)
      ==> (?(M':real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M':real)) /\
               (!(M'':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M'':real))
                    ==> (real_le:real->real->bool) (M':real) (M'':real))) [2]
  proof
    let M x be real;
    let P be real->bool;
    assume !(x:real).
               (P:real->bool) (x:real)
               ==> (real_le:real->real->bool) (x:real) (M:real) [3];
    assume (P:real->bool) (x:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(M:real).
             (!(x':real).
                  (P:real->bool) (x':real)
                  ==> (real_le:real->real->bool) (x':real) (M:real)) /\
             (!(M':real).
                  (!(x':real).
                       (P:real->bool) (x':real)
                       ==> (real_le:real->real->bool) (x':real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real))) [5]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [6];
      (P:real->bool) (x:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
      ?(x:real).
          (P:real->bool) (x:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),4,3,6,7;
      ?(M:real).
          !(x:real).
              (P:real->bool) (x:real)
              ==> (real_le:real->real->bool) (x:real) (M:real) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "M:real")),4,3,6,3;
      (?(x:real).
           (P:real->bool) (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real)) /\
      (?(M:real).
           !(x:real).
               (P:real->bool) (x:real)
               ==> (real_le:real->real->bool) (x:real) (M:real)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_COMPLETE_SOMEPOS),4,3,6,10;
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (?(M:real).
             (!(x':real).
                  (P:real->bool) (x':real)
                  ==> (real_le:real->real->bool) (x':real) (M:real)) /\
             (!(M':real).
                  (!(x':real).
                       (P:real->bool) (x':real)
                       ==> (real_le:real->real->bool) (x':real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real))) [11]
    proof
      assume (real_le:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [12];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (?(M:real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M:real)) /\
               (!(M':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [13]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_neg:real->real) (x:real)) [14];
        (P:real->bool)
        ((real_add:real->real->real) ((real_of_num:num->real)0)
        (x:real)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LE_REFL; REAL_ADD_LID]),4,3,12,14;
        ?(x':real).
            (P:real->bool)
            ((real_add:real->real->real) (x':real) (x:real)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x':real) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0")),4,3,12,14,15;
        !(x':real).
            (P:real->bool)
            ((real_add:real->real->real) (x':real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (M:real)
                ((real_neg:real->real) (x:real))) [17]
        proof
          let x' be real;
          (real_le:real->real->bool)
          ((real_add:real->real->real) (x':real)
          ((real_of_num:num->real)0))
          ((real_add:real->real->real) (M:real)
          ((real_neg:real->real) (x:real)))
          ==> (real_le:real->real->bool) (x':real)
              ((real_add:real->real->real) (M:real)
              ((real_neg:real->real) (x:real))) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]),4,3,12,14;
          (real_le:real->real->bool)
          ((real_add:real->real->real) (x':real)
          ((real_add:real->real->real) (x:real)
          ((real_neg:real->real) (x:real))))
          ((real_add:real->real->real) (M:real)
          ((real_neg:real->real) (x:real)))
          ==> (real_le:real->real->bool) (x':real)
              ((real_add:real->real->real) (M:real)
              ((real_neg:real->real) (x:real))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV]),4,3,12,14,18;
          (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_add:real->real->real) (x':real) (x:real))
          ((real_neg:real->real) (x:real)))
          ((real_add:real->real->real) (M:real)
          ((real_neg:real->real) (x:real)))
          ==> (real_le:real->real->bool) (x':real)
              ((real_add:real->real->real) (M:real)
              ((real_neg:real->real) (x:real))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),4,3,12,14,19;
          (real_le:real->real->bool)
          ((real_add:real->real->real) ((real_neg:real->real) (x:real))
          ((real_add:real->real->real) (x':real) (x:real)))
          ((real_add:real->real->real) ((real_neg:real->real) (x:real))
          (M:real))
          ==> (real_le:real->real->bool) (x':real)
              ((real_add:real->real->real) (M:real)
              ((real_neg:real->real) (x:real))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (ONCE_REWRITE_RULE [REAL_ADD_SYM]))),4,3,12,14,20;
          (real_le:real->real->bool)
          ((real_add:real->real->real) (x':real) (x:real))
          (M:real)
          ==> (real_le:real->real->bool) (x':real)
              ((real_add:real->real->real) (M:real)
              ((real_neg:real->real) (x:real))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "--x"))) (MATCH_MP REAL_LE_LADD_IMP))),4,3,12,14,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,12,14,22;
        ?(M:real).
            !(x':real).
                (P:real->bool)
                ((real_add:real->real->real) (x':real) (x:real))
                ==> (real_le:real->real->bool) (x':real) (M:real) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M + --x")),4,3,12,14,17;
        (?(x':real).
             (P:real->bool)
             ((real_add:real->real->real) (x':real) (x:real)) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x':real)) /\
        (?(M:real).
             !(x':real).
                 (P:real->bool)
                 ((real_add:real->real->real) (x':real) (x:real))
                 ==> (real_le:real->real->bool) (x':real) (M:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,12,14,16,23;
        !(B:real).
            (!(M':real).
                 (!(x':real).
                      (P:real->bool)
                      ((real_add:real->real->real) (x':real) (x:real))
                      ==> (real_le:real->real->bool) (x':real)
                          (M':real))
                 ==> (real_le:real->real->bool) (B:real) (M':real))
            ==> (!(x':real).
                     (P:real->bool)
                     ((real_add:real->real->real) (x':real) (x:real))
                     ==> (real_le:real->real->bool) (x':real) (B:real))
            ==> (?(M:real).
                     (!(x':real).
                          (P:real->bool) (x':real)
                          ==> (real_le:real->real->bool) (x':real)
                              (M:real)) /\
                     (!(M':real).
                          (!(x':real).
                               (P:real->bool) (x':real)
                               ==> (real_le:real->real->bool) (x':real)
                                   (M':real))
                          ==> (real_le:real->real->bool) (M:real)
                              (M':real))) [25]
        proof
          let B be real;
          assume !(M':real).
                     (!(x':real).
                          (P:real->bool)
                          ((real_add:real->real->real) (x':real)
                          (x:real))
                          ==> (real_le:real->real->bool) (x':real)
                              (M':real))
                     ==> (real_le:real->real->bool) (B:real) (M':real) [26];
          assume !(x':real).
                     (P:real->bool)
                     ((real_add:real->real->real) (x':real) (x:real))
                     ==> (real_le:real->real->bool) (x':real) (B:real) [27];
          !(x':real).
              (P:real->bool) (x':real)
              ==> (real_le:real->real->bool) (x':real)
                  ((real_add:real->real->real) (B:real) (x:real)) [28]
          proof
            let x' be real;
            (real_le:real->real->bool) (x':real)
            ((real_add:real->real->real) (B:real) (x:real))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real) (x':real)
                ((real_add:real->real->real)
                 ((real_neg:real->real) (x:real))
                ((real_add:real->real->real) (x:real) (x:real))))
                ((real_add:real->real->real) (M:real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (x:real) (B:real)) [29]
            proof
              assume (real_le:real->real->bool) (x':real)
                     ((real_add:real->real->real) (B:real) (x:real)) [30];
              assume (real_le:real->real->bool)
                     ((real_add:real->real->real) (x':real)
                     ((real_add:real->real->real)
                      ((real_neg:real->real) (x:real))
                     ((real_add:real->real->real) (x:real) (x:real))))
                     ((real_add:real->real->real) (M:real) (x:real)) [31];
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,14,27,26,31,30,30;
            (real_le:real->real->bool)
            ((real_add:real->real->real) (x':real)
            ((real_add:real->real->real)
             ((real_neg:real->real) (x:real))
            ((real_add:real->real->real) (x:real) (x:real))))
            ((real_add:real->real->real) (M:real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (B:real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (x:real) (B:real)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,12,14,27,26,29;
            (real_le:real->real->bool)
            ((real_add:real->real->real) (x':real)
            ((real_add:real->real->real)
             ((real_neg:real->real) (x:real))
            ((real_add:real->real->real) (x:real) (x:real))))
            ((real_add:real->real->real) (M:real) (x:real))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real) (x':real)
                ((real_of_num:num->real)0))
                ((real_add:real->real->real) (B:real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (x:real) (B:real)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]),4,3,12,14,27,26,32;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_sub:real->real->real) (x':real) (x:real))
             (x:real))
            (x:real))
            ((real_add:real->real->real) (M:real) (x:real))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_sub:real->real->real) (x':real) (x:real))
                (x:real))
                ((real_add:real->real->real) (B:real) (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (x:real) (B:real)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sub; GSYM REAL_ADD_ASSOC; REAL_ADD_LINV]),4,3,12,14,27,26,33;
            (real_le:real->real->bool)
            ((real_add:real->real->real) (x:real)
            ((real_add:real->real->real)
             ((real_sub:real->real->real) (x':real) (x:real))
            (x:real)))
            ((real_add:real->real->real) (x:real) (M:real))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real) (x:real)
                ((real_sub:real->real->real) (x':real) (x:real)))
                ((real_add:real->real->real) (x:real) (B:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (B:real) (x:real)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,14,27,26,34;
            (P:real->bool)
            ((real_add:real->real->real)
             ((real_sub:real->real->real) (x':real) (x:real))
            (x:real))
            ==> (real_le:real->real->bool) (x':real)
                ((real_add:real->real->real) (B:real) (x:real)) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (ANTE_RES_THEN
     ((o) ((o) MP_TAC (SPEC (parse_term "x:real")))
        (MATCH_MP REAL_LE_LADD_IMP)))),4,3,12,14,27,26,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(y:real) =\\n(real_add:real->real->real) ((real_sub:real->real->real) (y:real) (x:real))\\n(x:real)\"),\n      (then_\n         (then_ (REWRITE_TAC [real_sub; GSYM REAL_ADD_ASSOC; REAL_ADD_LINV])\n            (ONCE_REWRITE_TAC [REAL_ADD_SYM])) (REWRITE_TAC [REAL_ADD_LID]))) in\nGEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [lemma]"),4,3,12,14,27,26,36;
          !(M':real).
              (!(x':real).
                   (P:real->bool) (x':real)
                   ==> (real_le:real->real->bool) (x':real) (M':real))
              ==> (real_le:real->real->bool)
                  ((real_add:real->real->real) (B:real) (x:real))
                  (M':real) [37]
          proof
            let M' be real;
            assume !(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real)
                           (M':real) [38];
            !(z:real).
                (P:real->bool)
                ((real_add:real->real->real) (z:real) (x:real))
                ==> (real_le:real->real->bool) (z:real)
                    ((real_sub:real->real->real) (M':real) (x:real)) [39]
            proof
              let z be real;
              assume (P:real->bool)
                     ((real_add:real->real->real) (z:real) (x:real)) [40];
              (real_le:real->real->bool)
              ((real_add:real->real->real) (z:real) (x:real))
              (M':real) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,12,14,27,26,38,40,40;
              (real_add:real->real->real) (z:real)
              ((real_of_num:num->real)0) =
              (z:real) [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]),4,3,12,14,27,26,38,40;
              (real_add:real->real->real) (z:real)
              ((real_add:real->real->real) (x:real)
              ((real_neg:real->real) (x:real))) =
              (z:real) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV]),4,3,12,14,27,26,38,40,42;
              (real_add:real->real->real)
              ((real_add:real->real->real) (z:real) (x:real))
              ((real_neg:real->real) (x:real)) =
              (z:real) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),4,3,12,14,27,26,38,40,43;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_add:real->real->real) (z:real) (x:real))
              ((real_neg:real->real) (x:real))) =
              (real_le:real->real->bool) (z:real) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,12,14,27,26,38,40,44;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_add:real->real->real) (z:real) (x:real))
              ((real_neg:real->real) (x:real)))
              ((real_add:real->real->real) (M':real)
              ((real_neg:real->real) (x:real))) =
              (real_le:real->real->bool) (z:real)
              ((real_add:real->real->real) (M':real)
              ((real_neg:real->real) (x:real))) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),4,3,12,14,27,26,38,40,45;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_add:real->real->real) (z:real) (x:real))
              ((real_neg:real->real) (x:real)))
              ((real_add:real->real->real) (M':real)
              ((real_neg:real->real) (x:real)))
              ==> (real_le:real->real->bool) (z:real)
                  ((real_add:real->real->real) (M':real)
                  ((real_neg:real->real) (x:real))) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,12,14,27,26,38,40,46;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_add:real->real->real) (z:real) (x:real))
              ((real_neg:real->real) (x:real)))
              ((real_add:real->real->real) (M':real)
              ((real_neg:real->real) (x:real)))
              ==> (real_le:real->real->bool) (z:real)
                  ((real_sub:real->real->real) (M':real) (x:real)) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sub]),4,3,12,14,27,26,38,40,47;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_neg:real->real) (x:real))
              ((real_add:real->real->real) (z:real) (x:real)))
              ((real_add:real->real->real)
               ((real_neg:real->real) (x:real))
              (M':real))
              ==> (real_le:real->real->bool) (z:real)
                  ((real_sub:real->real->real) (M':real) (x:real)) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,14,27,26,38,40,48;
              (real_le:real->real->bool)
              ((real_add:real->real->real) (z:real) (x:real))
              (M':real)
              ==> (real_le:real->real->bool) (z:real)
                  ((real_sub:real->real->real) (M':real) (x:real)) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "--x"))) (MATCH_MP REAL_LE_LADD_IMP))),4,3,12,14,27,26,38,40,49;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_le:real->real->bool) ((real_add:real->real->real) (z:real) (x:real))\n(M':real)")
  MP_TAC),4,3,12,14,27,26,38,40,41,50;
            !(x':real).
                (P:real->bool)
                ((real_add:real->real->real) (x':real) (x:real))
                ==> (real_le:real->real->bool) (x':real)
                    ((real_sub:real->real->real) (M':real) (x:real)) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real")),4,3,12,14,27,26,38,39;
            (real_le:real->real->bool) (B:real)
            ((real_sub:real->real->real) (M':real) (x:real)) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,12,14,27,26,38,52;
            (real_add:real->real->real) (x:real) (B:real) =
            (real_add:real->real->real) (B:real) (x:real) [54]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC REAL_ADD_SYM),4,3,12,14,27,26,38;
            (real_add:real->real->real) (M':real)
            ((real_of_num:num->real)0) =
            (M':real) [55]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]),4,3,12,14,27,26,38;
            (real_add:real->real->real)
            ((real_add:real->real->real) (M':real)
            ((real_neg:real->real) (x:real)))
            (x:real) =
            (M':real) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC; REAL_ADD_LINV]),4,3,12,14,27,26,38,55;
            (real_add:real->real->real)
            ((real_sub:real->real->real) (M':real) (x:real))
            (x:real) =
            (M':real) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sub]),4,3,12,14,27,26,38,56;
            (real_add:real->real->real) (x:real)
            ((real_sub:real->real->real) (M':real) (x:real)) =
            (M':real) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,14,27,26,38,57;
            (real_le:real->real->bool)
            ((real_add:real->real->real) (x:real) (B:real))
            ((real_add:real->real->real) (x:real)
            ((real_sub:real->real->real) (M':real) (x:real))) =
            (real_le:real->real->bool)
            ((real_add:real->real->real) (B:real) (x:real))
            (M':real) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),4,3,12,14,27,26,38,54,58;
            (real_le:real->real->bool)
            ((real_add:real->real->real) (x:real) (B:real))
            ((real_add:real->real->real) (x:real)
            ((real_sub:real->real->real) (M':real) (x:real)))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real) (B:real) (x:real))
                (M':real) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,12,14,27,26,38,59;
            (real_le:real->real->bool) (B:real)
            ((real_sub:real->real->real) (M':real) (x:real))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real) (B:real) (x:real))
                (M':real) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "x:real"))) (MATCH_MP REAL_LE_LADD_IMP))),4,3,12,14,27,26,38,60;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_le:real->real->bool) (B:real)\n((real_sub:real->real->real) (M':real) (x:real))")
  MP_TAC),4,3,12,14,27,26,38,53,61;
          (!(x':real).
               (P:real->bool) (x':real)
               ==> (real_le:real->real->bool) (x':real)
                   ((real_add:real->real->real) (B:real) (x:real))) /\
          (!(M':real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M':real))
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real) (B:real) (x:real))
                   (M':real)) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,12,14,27,26,28,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(real_add:real->real->real) (B:real) (x:real)")),4,3,12,14,27,26,62;
        (?(M:real).
             (!(x':real).
                  (P:real->bool)
                  ((real_add:real->real->real) (x':real) (x:real))
                  ==> (real_le:real->real->bool) (x':real) (M:real)) /\
             (!(M':real).
                  (!(x':real).
                       (P:real->bool)
                       ((real_add:real->real->real) (x':real) (x:real))
                       ==> (real_le:real->real->bool) (x':real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real)))
        ==> (?(M:real).
                 (!(x':real).
                      (P:real->bool) (x':real)
                      ==> (real_le:real->real->bool) (x':real) (M:real)) /\
                 (!(M':real).
                      (!(x':real).
                           (P:real->bool) (x':real)
                           ==> (real_le:real->real->bool) (x':real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:real") STRIP_ASSUME_TAC)),4,3,12,14,25;
        (?(x':real).
             (P:real->bool)
             ((real_add:real->real->real) (x':real) (x:real)) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x':real)) /\
        (?(M:real).
             !(x':real).
                 (P:real->bool)
                 ((real_add:real->real->real) (x':real) (x:real))
                 ==> (real_le:real->real->bool) (x':real) (M:real))
        ==> ((?(x':real).
                  (P:real->bool)
                  ((real_add:real->real->real) (x':real) (x:real)) /\
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (x':real)) /\
             (?(M:real).
                  !(x':real).
                      (P:real->bool)
                      ((real_add:real->real->real) (x':real) (x:real))
                      ==> (real_le:real->real->bool) (x':real) (M:real))
             ==> (?(M:real).
                      (!(x':real).
                           (P:real->bool)
                           ((real_add:real->real->real) (x':real)
                           (x:real))
                           ==> (real_le:real->real->bool) (x':real)
                               (M:real)) /\
                      (!(M':real).
                           (!(x':real).
                                (P:real->bool)
                                ((real_add:real->real->real) (x':real)
                                (x:real))
                                ==> (real_le:real->real->bool)
                                    (x':real)
                                    (M':real))
                           ==> (real_le:real->real->bool) (M:real)
                               (M':real))))
        ==> (?(M:real).
                 (!(x':real).
                      (P:real->bool) (x':real)
                      ==> (real_le:real->real->bool) (x':real) (M:real)) /\
                 (!(M':real).
                      (!(x':real).
                           (P:real->bool) (x':real)
                           ==> (real_le:real->real->bool) (x':real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> a ==> (a ==> b) ==> c"))),4,3,12,14,63;
        ((?(x':real).
              (P:real->bool)
              ((real_add:real->real->real) (x':real) (x:real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x':real)) /\
         (?(M:real).
              !(x':real).
                  (P:real->bool)
                  ((real_add:real->real->real) (x':real) (x:real))
                  ==> (real_le:real->real->bool) (x':real) (M:real))
         ==> (?(M:real).
                  (!(x':real).
                       (P:real->bool)
                       ((real_add:real->real->real) (x':real) (x:real))
                       ==> (real_le:real->real->bool) (x':real)
                           (M:real)) /\
                  (!(M':real).
                       (!(x':real).
                            (P:real->bool)
                            ((real_add:real->real->real) (x':real)
                            (x:real))
                            ==> (real_le:real->real->bool) (x':real)
                                (M':real))
                       ==> (real_le:real->real->bool) (M:real)
                           (M':real))))
        ==> (?(M:real).
                 (!(x':real).
                      (P:real->bool) (x':real)
                      ==> (real_le:real->real->bool) (x':real) (M:real)) /\
                 (!(M':real).
                      (!(x':real).
                           (P:real->bool) (x':real)
                           ==> (real_le:real->real->bool) (x':real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [65]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (W ((o) ((o) (C SUBGOAL_THEN MP_TAC) (funpow 2 ((o) fst dest_imp))) snd)),4,3,12,14,24,64;
        ((?(x':real).
              (\(y:real).
                   (P:real->bool)
                   ((real_add:real->real->real) (y:real) (x:real)))
              (x':real) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x':real)) /\
         (?(M:real).
              !(x':real).
                  (\(y:real).
                       (P:real->bool)
                       ((real_add:real->real->real) (y:real) (x:real)))
                  (x':real)
                  ==> (real_le:real->real->bool) (x':real) (M:real))
         ==> (?(M:real).
                  (!(x':real).
                       (\(y:real).
                            (P:real->bool)
                            ((real_add:real->real->real) (y:real)
                            (x:real)))
                       (x':real)
                       ==> (real_le:real->real->bool) (x':real)
                           (M:real)) /\
                  (!(M':real).
                       (!(x':real).
                            (\(y:real).
                                 (P:real->bool)
                                 ((real_add:real->real->real) (y:real)
                                 (x:real)))
                            (x':real)
                            ==> (real_le:real->real->bool) (x':real)
                                (M':real))
                       ==> (real_le:real->real->bool) (M:real)
                           (M':real))))
        ==> (?(M:real).
                 (!(x':real).
                      (P:real->bool) (x':real)
                      ==> (real_le:real->real->bool) (x':real) (M:real)) /\
                 (!(M':real).
                      (!(x':real).
                           (P:real->bool) (x':real)
                           ==> (real_le:real->real->bool) (x':real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [66]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (BETA_TAC),4,3,12,14,65;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\(y:real). (P:real->bool) ((real_add:real->real->real) (y:real) (x:real))")
     REAL_COMPLETE_SOMEPOS)),4,3,12,14,66;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real)))
      ==> (?(M:real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M:real)) /\
               (!(M':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LID]),4,3,12,13;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      ((real_of_num:num->real)0))
      ==> (?(M:real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M:real)) /\
               (!(M':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [68]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,67;
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      (x:real))
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      ((real_of_num:num->real)0))
      ==> (?(M:real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M:real)) /\
               (!(M':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LINV]),4,3,12,68;
      (!(x':real).
           (real_le:real->real->bool)
           ((real_add:real->real->real) (x':real) (x:real))
           ((real_add:real->real->real) (x':real)
           ((real_of_num:num->real)0)))
      ==> (?(M:real).
               (!(x':real).
                    (P:real->bool) (x':real)
                    ==> (real_le:real->real->bool) (x':real) (M:real)) /\
               (!(M':real).
                    (!(x':real).
                         (P:real->bool) (x':real)
                         ==> (real_le:real->real->bool) (x':real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "--x")))),4,3,12,69;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP REAL_LE_LADD_IMP))),4,3,12,70;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (SPECL [parse_term "&0"; parse_term "x:real"] REAL_LE_TOTAL)),4,3,5,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

do_list reduce_interface
 ["+",`hreal_add:hreal->hreal->hreal`;
  "*",`hreal_mul:hreal->hreal->hreal`;
  "<=",`hreal_le:hreal->hreal->bool`;
  "inv",`hreal_inv:hreal->hreal`];;

do_list remove_interface ["**"; "++"; "<<="; "==="; "fn"; "afn"];;

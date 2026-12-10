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
  ("@binding:realax.ml:61:4:DIST_REFL:0", {miz|forall n. dist (n,n) = 0 by REWRITE_TAC [dist; SUB_REFL; ADD_CLAUSES];
|miz}));;

let DIST_LZERO = Miz3_inline.prove
 (`!n. dist(0,n) = n`,
  ("@binding:realax.ml:65:4:DIST_LZERO:0", {miz|forall n. dist (0,n) = n by REWRITE_TAC [dist; SUB_0; ADD_CLAUSES];
|miz}));;

let DIST_RZERO = Miz3_inline.prove
 (`!n. dist(n,0) = n`,
  ("@binding:realax.ml:69:4:DIST_RZERO:0", {miz|forall n. dist (n,0) = n by REWRITE_TAC [dist; SUB_0; ADD_CLAUSES];
|miz}));;

let DIST_SYM = Miz3_inline.prove
 (`!m n. dist(m,n) = dist(n,m)`,
  ("@binding:realax.ml:73:4:DIST_SYM:0", {miz|forall m n. dist (m,n) = dist (n,m) by (REWRITE_TAC [dist] THEN MATCH_ACCEPT_TAC ADD_SYM);
|miz}));;

let DIST_LADD = Miz3_inline.prove
 (`!m p n. dist(m + n,m + p) = dist(n,p)`,
  ("@binding:realax.ml:77:4:DIST_LADD:0", {miz|forall m p n. dist (m + n,m + p) = dist (n,p) by REWRITE_TAC [dist; SUB_ADD_LCANCEL];
|miz}));;

let DIST_RADD = Miz3_inline.prove
 (`!m p n. dist(m + p,n + p) = dist(m,n)`,
  ("@binding:realax.ml:81:4:DIST_RADD:0", {miz|forall m p n. dist (m + p,n + p) = dist (m,n) by REWRITE_TAC [dist; SUB_ADD_RCANCEL];
|miz}));;

let DIST_LADD_0 = Miz3_inline.prove
 (`!m n. dist(m + n,m) = n`,
  ("@binding:realax.ml:85:4:DIST_LADD_0:0", {miz|forall m n. dist (m + n,m) = n by REWRITE_TAC [dist; ADD_SUB2; ADD_SUBR2; ADD_CLAUSES];
|miz}));;

let DIST_RADD_0 = Miz3_inline.prove
 (`!m n. dist(m,m + n) = n`,
  ("@binding:realax.ml:89:4:DIST_RADD_0:0", {miz|forall m n. dist (m,m + n) = n by (ONCE_REWRITE_TAC [DIST_SYM] THEN MATCH_ACCEPT_TAC DIST_LADD_0);
|miz}));;

let DIST_LMUL = Miz3_inline.prove
 (`!m n p. m * dist(n,p) = dist(m * n,m * p)`,
  ("@binding:realax.ml:93:4:DIST_LMUL:0", {miz|forall m n p. m * dist (n,p) = dist (m * n,m * p) by REWRITE_TAC [dist; LEFT_ADD_DISTRIB; LEFT_SUB_DISTRIB];
|miz}));;

let DIST_RMUL = Miz3_inline.prove
 (`!m n p. dist(m,n) * p = dist(m * p,n * p)`,
  ("@binding:realax.ml:97:4:DIST_RMUL:0", {miz|forall m n p. dist (m,n) * p = dist (m * p,n * p) by REWRITE_TAC [dist; RIGHT_ADD_DISTRIB; RIGHT_SUB_DISTRIB];
|miz}));;

let DIST_EQ_0 = Miz3_inline.prove
 (`!m n. (dist(m,n) = 0) <=> (m = n)`,
  ("@binding:realax.ml:101:4:DIST_EQ_0:0", {miz|forall m n. dist (m,n) = 0 <=> m = n by REWRITE_TAC [dist; ADD_EQ_0; SUB_EQ_0; LE_ANTISYM];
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
    qed from REWRITE_TAC [GSYM ADD_ASSOC; LE_ADD; LE_ADD_LCANCEL];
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
      from REWRITE_TAC [ADD_ASSOC; LE_ADDR];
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
  ("@binding:realax.ml:156:4:DIST_TRIANGLE_LE:0", {miz|forall m n p q. dist (m,n) + dist (n,p) <= q ==> dist (m,p) <= q
proof
  let m n p q be num;
  assume dist (m,n) + dist (n,p) <= q [hyp];
  exists n. dist (m,p) <= n /\ n <= q [sufficient]
  proof
    take dist (m,n) + dist (n,p);
  qed by ASM_REWRITE_TAC [DIST_TRIANGLE], hyp;
qed by MATCH_MP_TAC LE_TRANS, sufficient;
|miz}));;

let DIST_TRIANGLES_LE = Miz3_inline.prove
 (`!m n p q r s.
        dist(m,n) <= r /\ dist(p,q) <= s ==> dist(m,p) <= dist(n,q) + r + s`,
  ("@binding:realax.ml:161:4:DIST_TRIANGLES_LE:0", {miz|forall m n p q r s.
    dist (m,n) <= r /\ dist (p,q) <= s
    ==> dist (m,p) <= dist (n,q) + r + s
proof
  let m n p q r s be num;
  assume dist (m,n) <= r /\ dist (p,q) <= s [hyp];
  exists n'. dist (m,n') + dist (n',p) <= dist (n,q) + r + s [sufficient]
  proof
    take n;
    dist (m,n) + dist (n,p) <= (r + s) + dist (n,q) [sufficient2]
    proof
      dist (m,n) + dist (n,p) <= r + s + dist (n,q) [sufficient3]
      proof
        dist (m,n) <= r /\ dist (n,p) <= s + dist (n,q) [sufficient4]
        proof
          dist (n,p) <= s + dist (n,q) [sufficient5]
          proof
            exists n'. dist (n,n') + dist (n',p) <= s + dist (n,q) [sufficient6]
            proof
              take q;
              dist (q,p) <= s [sufficient8] by (ONCE_REWRITE_TAC [DIST_SYM] THEN ASM_REWRITE_TAC []), hyp;
              dist (n,q) + dist (q,p) <= dist (n,q) + s [sufficient7] by REWRITE_TAC [LE_ADD_LCANCEL], sufficient8;
            qed by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], hyp, sufficient7;
          qed by MATCH_MP_TAC DIST_TRIANGLE_LE, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, sufficient5;
      qed by MATCH_MP_TAC LE_ADD2, sufficient4;
    qed by REWRITE_TAC [GSYM ADD_ASSOC], sufficient3;
  qed by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], hyp, sufficient2;
qed by MATCH_MP_TAC DIST_TRIANGLE_LE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful lemmas about bounds.                                               *)
(* ------------------------------------------------------------------------- *)

let BOUNDS_LINEAR = Miz3_inline.prove
 (`!A B C. (!n. A * n <= B * n + C) <=> A <= B`,
  ("@binding:realax.ml:176:4:BOUNDS_LINEAR:0", {miz|forall A B C. (forall n. A * n <= B * n + C) <=> A <= B
proof
  let A B C be num;
  (forall n. A * n <= B * n + C) ==> A <= B [forward]
  proof
    ~(A <= B) ==> ~(forall n. A * n <= B * n + C) [sufficient]
    proof
      B < A ==> ~(forall n. A * n <= B * n + C) [sufficient2]
      proof
        now [sufficient3]
          let d be num;
          thus ~(forall n. (B + SUC d) * n <= B * n + C)
          proof
            SUC d * SUC C <= C ==> false [sufficient5] by REWRITE_TAC [NOT_LE; MULT_CLAUSES; ADD_CLAUSES; LT_SUC_LE; ADD_ASSOC; LE_ADDR];
            ~(forall n. SUC d * n <= C) [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `SUC C`)), sufficient5;
          qed by REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL], sufficient4;
        end;
      qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LT_EXISTS])), sufficient3;
    qed by REWRITE_TAC [NOT_LE], sufficient2;
  qed by CONV_TAC CONTRAPOS_CONV, sufficient;
  A <= B ==> (forall n. A * n <= B * n + C) [backward]
  proof
    now [sufficient6]
      let d be num;
      thus forall n. A * n <= (A + d) * n + C by REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD];
    end;
  qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS])), sufficient6;
qed by EQ_TAC, forward, backward;
|miz}));;

let BOUNDS_LINEAR_0 = Miz3_inline.prove
 (`!A B. (!n. A * n <= B) <=> (A = 0)`,
  ("@binding:realax.ml:188:4:BOUNDS_LINEAR_0:0", {miz|forall A B. (forall n. A * n <= B) <=> A = 0
proof
  let A B be num;
  ((forall n. A * n <= 0 * n + B) <=> A <= 0)
  ==> ((forall n. A * n <= B) <=> A = 0) [sufficient] by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE];
qed by MP_TAC
  (SPECL [`A:num`; `0`; `B:num`]
     BOUNDS_LINEAR), sufficient;
|miz}));;

let BOUNDS_DIVIDED = Miz3_inline.prove
 (`!P. (?B. !n. P(n) <= B) <=>
       (?A B. !n. n * P(n) <= A * n + B)`,
  ("@binding:realax.ml:193:4:BOUNDS_DIVIDED:0", {miz|!P. ((exists B. forall n. P n <= B) <=>
(exists A B. forall n. n * P n <= A * n + B))
proof
  let P be num->num;
  (exists B. forall n. P n <= B)
  ==> (exists A B. forall n. n * P n <= A * n + B) [forward]
  proof
    assume exists B. forall n. P n <= B [given];
    consider B such that forall n. P n <= B [given_fact] by MESON_TAC, given;
    forall n. n * P n <= B * n + 0 [sufficient]
    proof
      let n be num;
      n * P n <= B * n [sufficient2] by (GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN ASM_REWRITE_TAC [LE_MULT_LCANCEL]), given_fact;
    qed by REWRITE_TAC [ADD_CLAUSES], sufficient2;
  qed by MAP_EVERY EXISTS_TAC [`B:num`; `0`], given_fact, sufficient;
  (exists A B. forall n. n * P n <= A * n + B)
  ==> (exists B. forall n. P n <= B) [backward]
  proof
    assume exists A B. forall n. n * P n <= A * n + B [given2];
    consider A B such that forall n. n * P n <= A * n + B [given_fact2] by MESON_TAC, given2;
    take P 0 + A + B;
    let n be num;
    (n * P n <= n * (P 0 + A + B) <=> n = 0 \/ P n <= P 0 + A + B)
    ==> P n <= P 0 + A + B [sufficient3]
    proof
      cases;
      suppose n = 0 [case_hyp];
      qed by ASM_REWRITE_TAC [LE_ADD], case_hyp;
      suppose ~(n = 0) [case_hyp2];
        (n * P n <= n * (P 0 + A + B) <=> P n <= P 0 + A + B)
        ==> P n <= P 0 + A + B [sufficient4]
        proof
          n * P n <= n * (P 0 + A + B) [sufficient5]
          proof
            exists n'. n * P n <= n' /\ n' <= n * (P 0 + A + B) [sufficient6]
            proof
              take A * n + B;
              A * n + B <= n * (P 0 + A + B) [sufficient7]
              proof
                A * n + B <= n * P 0 + n * A + n * B [sufficient8]
                proof
                  A * n + B <= (n * A + n * B) + n * P 0 [sufficient9]
                  proof
                    A * n + B <= (A * n + B * n) + P 0 * n [sufficient10]
                    proof
                      B <= B * n + P 0 * n [sufficient11]
                      proof
                        exists n'. B <= n' /\ n' <= B * n + P 0 * n [sufficient12]
                        proof
                          take B * n;
                          B <= B * n [sufficient13]
                          proof
                            ~(n = 0) ==> B <= B * n [sufficient14]
                            proof
                              forall n. ~(n = 0) ==> B <= B * n [sufficient15]
                              proof
                                ~(0 = 0) ==> B <= B * 0 [base] by ASM_REWRITE_TAC [MULT_CLAUSES; LE_ADD];
                                now [step]
                                  let n be num;
                                  thus ~(SUC n = 0) ==> B <= B * SUC n by ASM_REWRITE_TAC [MULT_CLAUSES; LE_ADD];
                                end;
                              qed by INDUCT_TAC, base, step;
                            qed by SPEC_TAC (`n:num`, `n:num`), given_fact2, sufficient15;
                          qed by MATCH_MP_TAC, sufficient14, case_hyp2;
                        qed by REWRITE_TAC [LE_ADD], sufficient13;
                      qed by MATCH_MP_TAC LE_TRANS, sufficient12;
                    qed by REWRITE_TAC [GSYM ADD_ASSOC; LE_ADD_LCANCEL], sufficient11;
                  qed by GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM], given_fact2, case_hyp2, sufficient10;
                qed by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], given_fact2, case_hyp2, sufficient9;
              qed by REWRITE_TAC [LEFT_ADD_DISTRIB], sufficient8;
            qed by ASM_REWRITE_TAC [], given_fact2, case_hyp2, sufficient7;
          qed by MATCH_MP_TAC LE_TRANS, sufficient6;
        qed by DISCH_THEN ((o) SUBST1_TAC SYM), given_fact2, case_hyp2, sufficient5;
      qed by ASM_REWRITE_TAC [LE_ADD], given_fact2, case_hyp2, sufficient4;
    end;
  qed by MP_TAC
    (SPECL
       [`n:num`;
       `(P:num->num) n`;
       `P(0) + A + B`] LE_MULT_LCANCEL), given_fact2, sufficient3;
qed by EQ_TAC, forward, backward;
|miz}));;

let BOUNDS_NOTZERO = Miz3_inline.prove
 (`!P A B. (P 0 0 = 0) /\ (!m n. P m n <= A * (m + n) + B) ==>
       (?B. !m n. P m n <= B * (m + n))`,
  ("@binding:realax.ml:216:4:BOUNDS_NOTZERO:0", {miz|!(P:num->num->num) (A:num) (B:num).
    (P:num->num->num) 0 0 = 0 /\
    (!(m:num) (n:num).
         (P:num->num->num) (m:num) (n:num) <=
         (A:num) * ((m:num) + (n:num)) + (B:num))
    ==> (?(B:num).
             !(m:num) (n:num).
                 (P:num->num->num) (m:num) (n:num) <=
                 (B:num) * ((m:num) + (n:num))) [1]
proof
  !(A:num) (B:num) (P:num->num->num).
      (!(m:num) (n:num).
           (P:num->num->num) (m:num) (n:num) <=
           (A:num) * ((m:num) + (n:num)) + (B:num))
      ==> (P:num->num->num) 0 0 = 0
      ==> (?(B:num).
               !(m:num) (n:num).
                   (P:num->num->num) (m:num) (n:num) <=
                   (B:num) * ((m:num) + (n:num))) [2]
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
  ("@binding:realax.ml:227:4:BOUNDS_IGNORE:0", {miz|forall P Q.
    (exists B. forall i. P i <= Q i + B) <=>
    (exists B N. forall i. N <= i ==> P i <= Q i + B)
proof
  let P Q be num->num;
  (exists B. forall i. P i <= Q i + B)
  ==> (exists B N. forall i. N <= i ==> P i <= Q i + B) [forward]
  proof
    assume exists B. forall i. P i <= Q i + B [given];
    consider B such that forall i. P i <= Q i + B [given_fact] by MESON_TAC, given;
  qed by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), given_fact;
  (exists B N. forall i. N <= i ==> P i <= Q i + B)
  ==> (exists B. forall i. P i <= Q i + B) [backward]
  proof
    assume exists B N. forall i. N <= i ==> P i <= Q i + B [given2];
    consider B N such that forall i. N <= i ==> P i <= Q i + B [given_fact2] by MESON_TAC, given2;
    (forall i. N <= i ==> P i <= Q i + B)
    ==> (exists B. forall i. P i <= Q i + B) [sufficient]
    proof
      forall B.
          (forall i. N <= i ==> P i <= Q i + B)
          ==> (exists B. forall i. P i <= Q i + B) [sufficient2]
      proof
        forall N B.
            (forall i. N <= i ==> P i <= Q i + B)
            ==> (exists B. forall i. P i <= Q i + B) [sufficient3]
        proof
          forall B.
              (forall i. 0 <= i ==> P i <= Q i + B)
              ==> (exists B. forall i. P i <= Q i + B) [base]
          proof
            forall B.
                (forall i. P i <= Q i + B) ==> (exists B. forall i. P i <= Q i + B) [sufficient4]
            proof
              let B be num;
              assume forall i. P i <= Q i + B [hyp];
            qed by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), hyp;
          qed by REWRITE_TAC [LE_0], sufficient4;
          now [step]
            let N be num;
            assume forall B.
                (forall i. N <= i ==> P i <= Q i + B)
                ==> (exists B. forall i. P i <= Q i + B) [hyp2];
            thus forall B.
                (forall i. SUC N <= i ==> P i <= Q i + B)
                ==> (exists B. forall i. P i <= Q i + B)
            proof
              let B be num;
              assume forall i. SUC N <= i ==> P i <= Q i + B [hyp3];
              exists B. forall i. N <= i ==> P i <= Q i + B [sufficient5]
              proof
                take B + P N;
                let i be num;
                assume N <= i [hyp4];
                cases;
                suppose SUC N <= i [case_hyp];
                  exists n. P i <= n /\ n <= Q i + B + P N [sufficient6]
                  proof
                    take Q i + B;
                    P i <= Q i + B [sufficient7] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp2, hyp3, hyp4, case_hyp;
                  qed by REWRITE_TAC [LE_ADD; ADD_ASSOC], sufficient7;
                qed by MATCH_MP_TAC LE_TRANS, sufficient6;
                suppose ~(SUC N <= i) [case_hyp2];
                  P N <= (Q N + B) + P N [sufficient12] by (ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [LE_ADD]), hyp2, hyp3, hyp4;
                  P N <= Q N + B + P N [sufficient11] by REWRITE_TAC [ADD_ASSOC], sufficient12;
                  i = N ==> P i <= Q i + B + P N [sufficient10] by DISCH_THEN SUBST1_TAC, hyp2, hyp3, hyp4, sufficient11;
                  i = N \/ i < N ==> P i <= Q i + B + P N [sufficient9] by ASM_REWRITE_TAC [GSYM NOT_LE], hyp2, hyp3, hyp4, sufficient10;
                  ~(SUC N <= i) ==> P i <= Q i + B + P N [sufficient8] by REWRITE_TAC [NOT_LE; LT], sufficient9;
                qed by MATCH_MP_TAC, sufficient8, case_hyp2;
              end;
            qed by FIRST_ASSUM MATCH_MP_TAC, hyp2, hyp3, sufficient5;
          end;
        qed by INDUCT_TAC, base, step;
      qed by SPEC_TAC (`N:num`, `N:num`), sufficient3;
    qed by SPEC_TAC (`B:num`, `B:num`), sufficient2;
  qed by MATCH_MP_TAC, sufficient, given_fact2;
qed by EQ_TAC, forward, backward;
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
  ("@binding:realax.ml:256:4:is_nadd_0:0", {miz|is_nadd (\n. 0) by REWRITE_TAC [is_nadd; MULT_CLAUSES; DIST_REFL; LE_0];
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
  ("@binding:realax.ml:270:4:NADD_CAUCHY:0", {miz|!x. (exists B.
    forall m n.
        dist (m * dest_nadd x n,n * dest_nadd x m) <= B * (m + n)) by REWRITE_TAC [GSYM is_nadd; nadd_rep; nadd_abs; ETA_AX];
|miz}));;

let NADD_BOUND = Miz3_inline.prove
 (`!x. ?A B. !n. fn x n <= A * n + B`,
  ("@binding:realax.ml:274:4:NADD_BOUND:0", {miz|forall x. exists A B. forall n. dest_nadd x n <= A * n + B
proof
  let x be nadd;
  now [sufficient]
    let B be num;
    assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B * (m + n) [hyp];
    thus exists A B. forall n. dest_nadd x n <= A * n + B
    proof
      forall n. dest_nadd x n <= (B + dest_nadd x 1) * n + B [sufficient2]
      proof
        let n be num;
        dist (n * dest_nadd x 1,1 * dest_nadd x n) <= B * (n + 1) [fact] by SPECL [`n:num`; `1`], hyp;
        dest_nadd x n <= n * dest_nadd x 1 + B * (n + 1)
        ==> dest_nadd x n <= (B + dest_nadd x 1) * n + B [sufficient5] by REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES; ADD_AC; MULT_AC];
        n * dest_nadd x 1 <= dest_nadd x n + B * (n + 1) /\
        dest_nadd x n <= n * dest_nadd x 1 + B * (n + 1)
        ==> dest_nadd x n <= (B + dest_nadd x 1) * n + B [sufficient4] by DISCH_THEN ((o) MP_TAC CONJUNCT2), sufficient5;
        dist (n * dest_nadd x 1,1 * dest_nadd x n) <= B * (n + 1)
        ==> dest_nadd x n <= (B + dest_nadd x 1) * n + B [sufficient3] by REWRITE_TAC [DIST_LE_CASES; MULT_CLAUSES], sufficient4;
      qed by MATCH_MP_TAC, sufficient3, fact;
    qed by MAP_EVERY EXISTS_TAC
      [`(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 1`;
      `B:num`], hyp, sufficient2;
  end;
qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_CAUCHY), sufficient;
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
      ==> (?(B:num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) * (n:num)),
                    (m:num) *
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B:num) * (m:num) + (B:num)) [2]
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
            (d:num) [13] from REWRITE_TAC [GSYM EXISTS_REFL];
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
      ==> (?(B:num).
               !(m:num) (n:num).
                   (dist:num#num->num)
                   ((dest_nadd:nadd->num->num) (x:nadd)
                    ((m:num) + (n:num)),
                    (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                    (dest_nadd:nadd->num->num) (x:nadd) (n:num)) <=
                   (B:num)) [2]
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
  ("@binding:realax.ml:322:4:NADD_SUC:0", {miz|!x. (exists B. forall n. dist (dest_nadd x (SUC n),dest_nadd x n) <= B)
proof
  let x be nadd;
  now [sufficient]
    let B be num;
    assume forall m n.
        dist (dest_nadd x (m + n),dest_nadd x m + dest_nadd x n) <= B [hyp];
    thus exists B. forall n. dist (dest_nadd x (SUC n),dest_nadd x n) <= B
    proof
      take B + dest_nadd x 1;
      let n be num;
      exists n'.
          dist (dest_nadd x (SUC n),n') + dist (n',dest_nadd x n) <=
          B + dest_nadd x 1 [sufficient2]
      proof
        take dest_nadd x n + dest_nadd x 1;
        dist (dest_nadd x (n + 1),dest_nadd x n + dest_nadd x 1) <= B /\
        dist (dest_nadd x n + dest_nadd x 1,dest_nadd x n) <= dest_nadd x 1 [sufficient4] by ASM_REWRITE_TAC [DIST_LADD_0; LE_REFL], hyp;
        dist (dest_nadd x (n + 1),dest_nadd x n + dest_nadd x 1) +
        dist (dest_nadd x n + dest_nadd x 1,dest_nadd x n) <=
        B + dest_nadd x 1 [sufficient3] by MATCH_MP_TAC LE_ADD2, sufficient4;
      qed by ASM_REWRITE_TAC [ADD1], hyp, sufficient3;
    qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient2;
  end;
qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_ADDITIVE), sufficient;
|miz}));;

let NADD_DIST_LEMMA = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x (m + n),fn x m) <= B * n`,
  ("@binding:realax.ml:331:4:NADD_DIST_LEMMA:0", {miz|!x. (exists B. forall m n. dist (dest_nadd x (m + n),dest_nadd x m) <= B * n)
proof
  let x be nadd;
  now [sufficient]
    let B be num;
    assume forall n. dist (dest_nadd x (SUC n),dest_nadd x n) <= B [hyp];
    thus exists B. forall m n. dist (dest_nadd x (m + n),dest_nadd x m) <= B * n
    proof
      forall m n. dist (dest_nadd x (m + n),dest_nadd x m) <= B * n [sufficient2]
      proof
        let m be num;
        dist (dest_nadd x (m + 0),dest_nadd x m) <= B * 0 [base] by REWRITE_TAC [ADD_CLAUSES; DIST_REFL; LE_0];
        now [step]
          let n be num;
          assume dist (dest_nadd x (m + n),dest_nadd x m) <= B * n [hyp2];
          thus dist (dest_nadd x (m + SUC n),dest_nadd x m) <= B * SUC n
          proof
            dist (dest_nadd x (SUC (m + n)),dest_nadd x m) <= B * SUC n [sufficient3]
            proof
              exists n'.
                  dist (dest_nadd x (SUC (m + n)),n') + dist (n',dest_nadd x m) <=
                  B * SUC n [sufficient4]
              proof
                take dest_nadd x (m + n);
                dist (dest_nadd x ((m + n) + 1),dest_nadd x (m + n)) <= B * 1 /\
                dist (dest_nadd x (m + n),dest_nadd x m) <= B * n [sufficient7] by ASM_REWRITE_TAC [GSYM ADD1; MULT_CLAUSES], hyp, hyp2;
                dist (dest_nadd x ((m + n) + 1),dest_nadd x (m + n)) +
                dist (dest_nadd x (m + n),dest_nadd x m) <=
                B * 1 + B * n [sufficient6] by MATCH_MP_TAC LE_ADD2, sufficient7;
                dist (dest_nadd x ((m + n) + 1),dest_nadd x (m + n)) +
                dist (dest_nadd x (m + n),dest_nadd x m) <=
                B * n + B * 1 [sufficient5] by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], hyp, hyp2, sufficient6;
              qed by REWRITE_TAC [ADD1; LEFT_ADD_DISTRIB], sufficient5;
            qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient4;
          qed by REWRITE_TAC [ADD_CLAUSES; DIST_REFL; LE_0], sufficient3;
        end;
      qed by INDUCT_TAC, base, step;
    qed by EXISTS_TAC `B:num`, hyp, sufficient2;
  end;
qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_SUC), sufficient;
|miz}));;

let NADD_DIST = Miz3_inline.prove
 (`!x. ?B. !m n. dist(fn x m,fn x n) <= B * dist(m,n)`,
  ("@binding:realax.ml:342:4:NADD_DIST:0", {miz|!x. (exists B.
    forall m n. dist (dest_nadd x m,dest_nadd x n) <= B * dist (m,n))
proof
  let x be nadd;
  now [sufficient]
    let B be num;
    assume forall m n. dist (dest_nadd x (m + n),dest_nadd x m) <= B * n [hyp];
    thus exists B.
        forall m n. dist (dest_nadd x m,dest_nadd x n) <= B * dist (m,n)
    proof
      forall m n. dist (dest_nadd x m,dest_nadd x n) <= B * dist (m,n) [sufficient2]
      proof
        let m n be num;
        m <= n ==> dist (dest_nadd x m,dest_nadd x n) <= B * dist (m,n) [first]
        proof
          now [sufficient3]
            let d be num;
            thus dist (dest_nadd x m,dest_nadd x (m + d)) <= B * dist (m,m + d) by (ONCE_REWRITE_TAC [DIST_SYM] THEN ASM_REWRITE_TAC [DIST_LADD_0]), hyp;
          end;
        qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (ONCE_REWRITE_RULE [LE_EXISTS])), hyp, sufficient3;
        n <= m ==> dist (dest_nadd x m,dest_nadd x n) <= B * dist (m,n) [second]
        proof
          now [sufficient4]
            let d be num;
            thus dist (dest_nadd x (n + d),dest_nadd x n) <= B * dist (n + d,n) by ASM_REWRITE_TAC [DIST_LADD_0], hyp;
          end;
        qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (ONCE_REWRITE_RULE [LE_EXISTS])), hyp, sufficient4;
      qed by DISJ_CASES_THEN MP_TAC
        (SPECL [`m:num`; `n:num`] LE_CASES), hyp, first, second;
    qed by EXISTS_TAC `B:num`, hyp, sufficient2;
  end;
qed by X_CHOOSE_TAC `B:num`
  (SPEC `x:nadd` NADD_DIST_LEMMA), sufficient;
|miz}));;

let NADD_ALTMUL = Miz3_inline.prove
 (`!x y. ?A B. !n. dist(n * fn x (fn y n),fn x n * fn y n) <= A * n + B`,
  ("@binding:realax.ml:351:4:NADD_ALTMUL:0", {miz|!x y. (exists A B.
    forall n.
        dist
        (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
        A * n + B)
proof
  let x y be nadd;
  now [sufficient]
    let B be num;
    assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B * (m + n) [hyp];
    thus exists A B.
        forall n.
            dist
            (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
            A * n + B
    proof
      (exists A B. forall n. dest_nadd y n <= A * n + B)
      ==> (exists A B.
               forall n.
                   dist
                   (n * dest_nadd x (dest_nadd y n),
                    dest_nadd x n * dest_nadd y n) <=
                   A * n + B) [sufficient2]
      proof
        assume exists A B. forall n. dest_nadd y n <= A * n + B [given];
        consider M L such that forall n. dest_nadd y n <= M * n + L [given_fact] by MESON_TAC, given;
        forall n.
            dist
            (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
            (B * (1 + M)) * n + B * L [sufficient3]
        proof
          let n be num;
          dist (n * dest_nadd x (dest_nadd y n),dest_nadd y n * dest_nadd x n) <=
          (B * (1 + M)) * n + B * L [sufficient4]
          proof
            exists n'.
                dist
                (n * dest_nadd x (dest_nadd y n),dest_nadd y n * dest_nadd x n) <=
                n' /\
                n' <= (B * (1 + M)) * n + B * L [sufficient5]
            proof
              take B * (n + dest_nadd y n);
              B * dest_nadd y n <= (B * M) * n + B * L [sufficient8] by ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; GSYM MULT_ASSOC; LE_MULT_LCANCEL], given_fact;
              B * n + B * dest_nadd y n <= ((B * 1) * n + (B * M) * n) + B * L [sufficient7] by REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD_LCANCEL], sufficient8;
              B * (n + dest_nadd y n) <= (B * (1 + M)) * n + B * L [sufficient6] by REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB], sufficient7;
            qed by ASM_REWRITE_TAC [], hyp, given_fact, sufficient6;
          qed by MATCH_MP_TAC LE_TRANS, sufficient5;
        qed by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) [MULT_SYM], hyp, given_fact, sufficient4;
      qed by MAP_EVERY EXISTS_TAC [`B * (1 + M)`; `B * L`], hyp, given_fact, sufficient3;
    qed by MP_TAC (SPEC `y:nadd` NADD_BOUND), hyp, sufficient2;
  end;
qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_CAUCHY), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the equivalence relation and proof that it *is* one.        *)
(* ------------------------------------------------------------------------- *)

override_interface ("===",`(nadd_eq):nadd->nadd->bool`);;

let nadd_eq = new_definition
  `x === y <=> ?B. !n. dist(fn x n,fn y n) <= B`;;

let NADD_EQ_REFL = Miz3_inline.prove
 (`!x. x === x`,
  ("@binding:realax.ml:372:4:NADD_EQ_REFL:0", {miz|forall x. nadd_eq x x
proof
  let x be nadd;
qed by REWRITE_TAC [nadd_eq; DIST_REFL; LE_0];
|miz}));;

let NADD_EQ_SYM = Miz3_inline.prove
 (`!x y. x === y <=> y === x`,
  ("@binding:realax.ml:376:4:NADD_EQ_SYM:0", {miz|forall x y. nadd_eq x y <=> nadd_eq y x
proof
  let x y be nadd;
  (exists B. forall n. dist (dest_nadd x n,dest_nadd y n) <= B) <=>
  (exists B. forall n. dist (dest_nadd y n,dest_nadd x n) <= B) [sufficient] by (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [DIST_SYM] THEN REFL_TAC);
qed by REWRITE_TAC [nadd_eq], sufficient;
|miz}));;

let NADD_EQ_TRANS = Miz3_inline.prove
 (`!x y z. x === y /\ y === z ==> x === z`,
  ("@binding:realax.ml:381:4:NADD_EQ_TRANS:0", {miz|forall x y z. nadd_eq x y /\ nadd_eq y z ==> nadd_eq x z
proof
  let x y z be nadd;
  (exists B. forall n. dist (dest_nadd x n,dest_nadd y n) <= B) /\
  (exists B. forall n. dist (dest_nadd y n,dest_nadd z n) <= B)
  ==> (exists B. forall n. dist (dest_nadd x n,dest_nadd z n) <= B) [sufficient]
  proof
    assume (exists B. forall n. dist (dest_nadd x n,dest_nadd y n) <= B) /\
    (exists B. forall n. dist (dest_nadd y n,dest_nadd z n) <= B) [given];
    consider B1 such that forall n. dist (dest_nadd x n,dest_nadd y n) <= B1 [given_fact] by MESON_TAC, given;
    consider B2 such that forall n. dist (dest_nadd y n,dest_nadd z n) <= B2 [given_fact2] by MESON_TAC, given;
    take B1 + B2;
    let n be num;
    exists n'. dist (dest_nadd x n,n') + dist (n',dest_nadd z n) <= B1 + B2 [sufficient2]
    proof
      take dest_nadd y n;
      dist (dest_nadd x n,dest_nadd y n) <= B1 /\
      dist (dest_nadd y n,dest_nadd z n) <= B2 [sufficient3] by ASM_REWRITE_TAC [], given_fact, given_fact2;
    qed by MATCH_MP_TAC LE_ADD2, sufficient3;
  qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient2;
qed by REWRITE_TAC [nadd_eq], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection of the natural numbers.                                         *)
(* ------------------------------------------------------------------------- *)

override_interface ("&",`nadd_of_num:num->nadd`);;

let nadd_of_num = new_definition
  `&k = afn(\n. k * n)`;;

let NADD_OF_NUM = Miz3_inline.prove
 (`!k. fn(&k) = \n. k * n`,
  ("@binding:realax.ml:399:4:NADD_OF_NUM:0", {miz|forall k. dest_nadd (nadd_of_num k) = (\n. k * n) by REWRITE_TAC [nadd_of_num; GSYM nadd_rep; is_nadd; DIST_REFL; LE_0; MULT_AC];
|miz}));;

let NADD_OF_NUM_WELLDEF = Miz3_inline.prove
 (`!m n. (m = n) ==> &m === &n`,
  ("@binding:realax.ml:404:4:NADD_OF_NUM_WELLDEF:0", {miz|forall m n. m = n ==> nadd_eq (nadd_of_num m) (nadd_of_num n)
proof
  let m n be num;
  nadd_eq (nadd_of_num n) (nadd_of_num n) [sufficient] by MATCH_ACCEPT_TAC NADD_EQ_REFL;
qed by DISCH_THEN SUBST1_TAC, sufficient;
|miz}));;

let NADD_OF_NUM_EQ = Miz3_inline.prove
 (`!m n. (&m === &n) <=> (m = n)`,
  ("@binding:realax.ml:409:4:NADD_OF_NUM_EQ:0", {miz|forall m n. nadd_eq (nadd_of_num m) (nadd_of_num n) <=> m = n
proof
  let m n be num;
  nadd_eq (nadd_of_num m) (nadd_of_num n) ==> m = n [forward] by REWRITE_TAC [nadd_eq; NADD_OF_NUM; GSYM DIST_RMUL; BOUNDS_LINEAR_0; DIST_EQ_0];
  m = n ==> nadd_eq (nadd_of_num m) (nadd_of_num n) [backward] by REWRITE_TAC [NADD_OF_NUM_WELLDEF];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of (reflexive) ordering and the only special property needed.  *)
(* ------------------------------------------------------------------------- *)

override_interface ("<<=",`nadd_le:nadd->nadd->bool`);;

let nadd_le = new_definition
  `x <<= y <=> ?B. !n. fn x n <= fn y n + B`;;

let NADD_LE_WELLDEF_LEMMA = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' /\ x <<= y ==> x' <<= y'`,
  ("@binding:realax.ml:424:4:NADD_LE_WELLDEF_LEMMA:0", {miz|forall x x' y y'.
    nadd_eq x x' /\ nadd_eq y y' /\ nadd_le x y ==> nadd_le x' y'
proof
  let x x' y y' be nadd;
  (exists B. forall n. dist (dest_nadd x n,dest_nadd x' n) <= B) /\
  (exists B. forall n. dist (dest_nadd y n,dest_nadd y' n) <= B) /\
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B)
  ==> (exists B. forall n. dest_nadd x' n <= dest_nadd y' n + B) [sufficient]
  proof
    (exists B.
         (forall n. dest_nadd x n <= dest_nadd x' n + B) /\
         (forall n. dest_nadd x' n <= dest_nadd x n + B)) /\
    (exists B.
         (forall n. dest_nadd y n <= dest_nadd y' n + B) /\
         (forall n. dest_nadd y' n <= dest_nadd y n + B)) /\
    (exists B. forall n. dest_nadd x n <= dest_nadd y n + B)
    ==> (exists B. forall n. dest_nadd x' n <= dest_nadd y' n + B) [sufficient2]
    proof
      now [sufficient3]
        let B1 be num;
        assume (forall n. dest_nadd x n <= dest_nadd x' n + B1) /\
        (forall n. dest_nadd x' n <= dest_nadd x n + B1) [hyp];
        thus (exists B.
             (forall n. dest_nadd y n <= dest_nadd y' n + B) /\
             (forall n. dest_nadd y' n <= dest_nadd y n + B)) /\
        (exists B. forall n. dest_nadd x n <= dest_nadd y n + B)
        ==> (exists B. forall n. dest_nadd x' n <= dest_nadd y' n + B)
        proof
          now [sufficient4]
            let B2 be num;
            assume (forall n. dest_nadd y n <= dest_nadd y' n + B2) /\
            (forall n. dest_nadd y' n <= dest_nadd y n + B2) [hyp2];
            thus (exists B. forall n. dest_nadd x n <= dest_nadd y n + B)
            ==> (exists B. forall n. dest_nadd x' n <= dest_nadd y' n + B)
            proof
              assume exists B. forall n. dest_nadd x n <= dest_nadd y n + B [given];
              consider B such that forall n. dest_nadd x n <= dest_nadd y n + B [given_fact] by MESON_TAC, given;
              take (B2 + B) + B1;
              let n be num;
              dest_nadd x n <= (dest_nadd y' n + B2) + B [sufficient6] by (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP) THEN ASM_REWRITE_TAC [LE_ADD_RCANCEL]), hyp, hyp2, given_fact;
              dest_nadd x n + B1 <= dest_nadd y' n + (B2 + B) + B1 [sufficient5] by REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL], sufficient6;
            qed by FIRST_ASSUM ((o) ((o) MATCH_MP_TAC LE_IMP) CONJUNCT2), hyp, hyp2, given_fact, sufficient5;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `B2:num`) MP_TAC), hyp, sufficient4;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `B1:num`) MP_TAC), sufficient3;
  qed by REWRITE_TAC [DIST_LE_CASES; FORALL_AND_THM], sufficient2;
qed by REWRITE_TAC [nadd_eq; nadd_le], sufficient;
|miz}));;

let NADD_LE_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' ==> (x <<= y <=> x' <<= y')`,
  ("@binding:realax.ml:436:4:NADD_LE_WELLDEF:0", {miz|forall x x' y y'.
    nadd_eq x x' /\ nadd_eq y y' ==> (nadd_le x y <=> nadd_le x' y')
proof
  let x x' y y' be nadd;
  assume nadd_eq x x' /\ nadd_eq y y' [hyp];
  now [forward]
    assume nadd_le x y [hyp2];
    thus nadd_le x' y'
    proof
      exists x y. nadd_eq x x' /\ nadd_eq y y' /\ nadd_le x y [sufficient] by (MAP_EVERY EXISTS_TAC [`x:nadd`; `y:nadd`] THEN ASM_REWRITE_TAC []), hyp, hyp2;
    qed by MATCH_MP_TAC NADD_LE_WELLDEF_LEMMA, sufficient;
  end;
  now [backward]
    assume nadd_le x' y' [hyp3];
    thus nadd_le x y
    proof
      nadd_eq x' x /\ nadd_eq y' y /\ nadd_le x' y' [sufficient3] by (ONCE_REWRITE_TAC [NADD_EQ_SYM] THEN ASM_REWRITE_TAC []), hyp, hyp3;
      exists x' y'. nadd_eq x' x /\ nadd_eq y' y /\ nadd_le x' y' [sufficient2] by MAP_EVERY EXISTS_TAC [`x':nadd`; `y':nadd`], hyp, hyp3, sufficient3;
    qed by MATCH_MP_TAC NADD_LE_WELLDEF_LEMMA, sufficient2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let NADD_LE_REFL = Miz3_inline.prove
 (`!x. x <<= x`,
  ("@binding:realax.ml:445:4:NADD_LE_REFL:0", {miz|forall x. nadd_le x x by REWRITE_TAC [nadd_le; LE_ADD];
|miz}));;

let NADD_LE_TRANS = Miz3_inline.prove
 (`!x y z. x <<= y /\ y <<= z ==> x <<= z`,
  ("@binding:realax.ml:449:4:NADD_LE_TRANS:0", {miz|forall x y z. nadd_le x y /\ nadd_le y z ==> nadd_le x z
proof
  let x y z be nadd;
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) /\
  (exists B. forall n. dest_nadd y n <= dest_nadd z n + B)
  ==> (exists B. forall n. dest_nadd x n <= dest_nadd z n + B) [sufficient]
  proof
    now [sufficient2]
      let B1 be num;
      assume forall n. dest_nadd x n <= dest_nadd y n + B1 [hyp];
      thus (exists B. forall n. dest_nadd y n <= dest_nadd z n + B)
      ==> (exists B. forall n. dest_nadd x n <= dest_nadd z n + B)
      proof
        assume exists B. forall n. dest_nadd y n <= dest_nadd z n + B [given];
        consider B2 such that forall n. dest_nadd y n <= dest_nadd z n + B2 [given_fact] by MESON_TAC, given;
        take B2 + B1;
        let n be num;
      qed by (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP) THEN ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL]), hyp, given_fact;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `B1:num`) MP_TAC), sufficient2;
qed by REWRITE_TAC [nadd_le], sufficient;
|miz}));;

let NADD_LE_ANTISYM = Miz3_inline.prove
 (`!x y. x <<= y /\ y <<= x <=> (x === y)`,
  ("@binding:realax.ml:458:4:NADD_LE_ANTISYM:0", {miz|forall x y. nadd_le x y /\ nadd_le y x <=> nadd_eq x y
proof
  let x y be nadd;
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) /\
  (exists B. forall n. dest_nadd y n <= dest_nadd x n + B) <=>
  (exists B.
       forall n.
           dest_nadd x n <= dest_nadd y n + B /\
           dest_nadd y n <= dest_nadd x n + B) [sufficient]
  proof
    (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) /\
    (exists B. forall n. dest_nadd y n <= dest_nadd x n + B)
    ==> (exists B.
             forall n.
                 dest_nadd x n <= dest_nadd y n + B /\
                 dest_nadd y n <= dest_nadd x n + B) [forward]
    proof
      assume (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) /\
      (exists B. forall n. dest_nadd y n <= dest_nadd x n + B) [given];
      consider B1 such that forall n. dest_nadd x n <= dest_nadd y n + B1 [given_fact] by MESON_TAC, given;
      consider B2 such that forall n. dest_nadd y n <= dest_nadd x n + B2 [given_fact2] by MESON_TAC, given;
      take B1 + B2;
      let n be num;
      thus dest_nadd x n <= dest_nadd y n + B1 + B2 by (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP) THEN ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL; LE_ADD; LE_ADDR]), given_fact, given_fact2;
      thus dest_nadd y n <= dest_nadd x n + B1 + B2 by (FIRST_ASSUM ((o) MATCH_MP_TAC LE_IMP) THEN ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL; LE_ADD; LE_ADDR]), given_fact, given_fact2;
    end;
    (exists B.
         forall n.
             dest_nadd x n <= dest_nadd y n + B /\
             dest_nadd y n <= dest_nadd x n + B)
    ==> (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) /\
        (exists B. forall n. dest_nadd y n <= dest_nadd x n + B) [backward]
    proof
      assume exists B.
          forall n.
              dest_nadd x n <= dest_nadd y n + B /\
              dest_nadd y n <= dest_nadd x n + B [given2];
      consider B such that forall n.
          dest_nadd x n <= dest_nadd y n + B /\
          dest_nadd y n <= dest_nadd x n + B [given_fact3] by MESON_TAC, given2;
      thus exists B. forall n. dest_nadd x n <= dest_nadd y n + B by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), given_fact3;
      thus exists B. forall n. dest_nadd y n <= dest_nadd x n + B by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), given_fact3;
    end;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [nadd_le; nadd_eq; DIST_LE_CASES], sufficient;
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
      !(B:num).
          ?(n:num).
              ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [5]
      proof
        let B be num;
        !(n:num).
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
            (B:num) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)
            ==> (?(n:num).
                     ~((n:num) = 0) /\
                     (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                     (B:num) <
                     (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [6]
        proof
          let n be num;
          assume (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                 (B:num) +
                 (dest_nadd:nadd->num->num) (x:nadd) 0 <
                 (dest_nadd:nadd->num->num) (x:nadd) (n:num) [7];
          (n:num) = 0
          ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (B:num) +
              (dest_nadd:nadd->num->num) (x:nadd) 0 <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num)
          ==> ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [8]
          proof
            assume (n:num) = 0 [9];
          qed
            by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_LT; ADD_ASSOC; LE_ADDR]),9;
          ~((n:num) = 0)
          ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
              (B:num) +
              (dest_nadd:nadd->num->num) (x:nadd) 0 <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num)
          ==> ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [10]
          proof
            assume ~((n:num) = 0) [11];
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <=
            ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 [12]
              by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_ASSOC; LE_ADD]),11;
            (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
            (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)
            ==> (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
                (dest_nadd:nadd->num->num) (x:nadd) 0 [13]
              by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MATCH_MP_TAC LE_IMP)),11,12;
            ~((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num))
            ==> ~(((dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B:num)) +
                  (dest_nadd:nadd->num->num) (x:nadd) 0 <
                  (dest_nadd:nadd->num->num) (x:nadd) (n:num)) [14]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LT]),11,13;
            ((dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num)) +
            (dest_nadd:nadd->num->num) (x:nadd) 0 <
            (dest_nadd:nadd->num->num) (x:nadd) (n:num)
            ==> (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
                (dest_nadd:nadd->num->num) (x:nadd) (n:num) [15]
              by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),11,14;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_LT; ADD_ASSOC; LE_ADDR]),11,15;
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
          (B:num) +
          (dest_nadd:nadd->num->num) (x:nadd) 0 <
          (dest_nadd:nadd->num->num) (x:nadd) (n:num)
          ==> ~((n:num) = 0) /\
              (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
              (dest_nadd:nadd->num->num) (x:nadd) (n:num) [16]
            by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,10;
          ~((n:num) = 0) /\
          (dest_nadd:nadd->num->num) (y:nadd) (n:num) + (B:num) <
          (dest_nadd:nadd->num->num) (x:nadd) (n:num) [17]
            by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,16;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),7,17;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "n:num"))
     (SPEC (parse_term "(B:num) + (dest_nadd:nadd->num->num) (x:nadd) 0")))),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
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
          (!(m:num) (n:num).
               (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) +
               (B2:num) * ((m:num) + (n:num)) /\
               (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
               (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
               (B2:num) * ((m:num) + (n:num)))
          ==> (!(m:num) (n:num).
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                   (B1:num) * ((m:num) + (n:num)) /\
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B1:num) * ((m:num) + (n:num)))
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
          (!(m:num) (n:num).
               (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) <=
               (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) +
               (B2:num) * ((m:num) + (n:num)) /\
               (n:num) * (dest_nadd:nadd->num->num) (y:nadd) (m:num) <=
               (m:num) * (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
               (B2:num) * ((m:num) + (n:num)))
          ==> (!(m:num) (n:num).
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                   (B1:num) * ((m:num) + (n:num)) /\
                   (n:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                   (m:num) *
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
                   (B1:num) * ((m:num) + (n:num)))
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
                   (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) <=
                   (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) +
                   (B1:num) * ((m:num) + (n:num)) /\
                   (n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num) <=
                   (m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num) +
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
              (?(n:num).
                   ~((n:num) = 0) /\
                   (dest_nadd:nadd->num->num) (y:nadd) (n:num) +
                   (B1:num) +
                   (B2:num) <
                   (dest_nadd:nadd->num->num) (x:nadd) (n:num)) /\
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
  ("@binding:realax.ml:502:4:NADD_ARCH:0", {miz|forall x. exists n. nadd_le x (nadd_of_num n) by REWRITE_TAC [nadd_le; NADD_OF_NUM; NADD_BOUND];
|miz}));;

let NADD_OF_NUM_LE = Miz3_inline.prove
 (`!m n. (&m <<= &n) <=> m <= n`,
  ("@binding:realax.ml:506:4:NADD_OF_NUM_LE:0", {miz|forall m n. nadd_le (nadd_of_num m) (nadd_of_num n) <=> m <= n
proof
  let m n be num;
qed by REWRITE_TAC [nadd_le; NADD_OF_NUM; BOUNDS_LINEAR];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Addition.                                                                 *)
(* ------------------------------------------------------------------------- *)

override_interface ("++",`nadd_add:nadd->nadd->nadd`);;

let nadd_add = new_definition
  `x ++ y = afn(\n. fn x n + fn y n)`;;

let NADD_ADD = Miz3_inline.prove
 (`!x y. fn(x ++ y) = \n. fn x n + fn y n`,
  ("@binding:realax.ml:520:4:NADD_ADD:0", {miz|forall x y.
    dest_nadd (nadd_add x y) = (\n. dest_nadd x n + dest_nadd y n)
proof
  let x y be nadd;
  exists B.
      forall m n.
          dist
          (m * (dest_nadd x n + dest_nadd y n),
           n * (dest_nadd x m + dest_nadd y m)) <=
          B * (m + n) [sufficient]
  proof
    now [sufficient2]
      let B1 be num;
      assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B1 * (m + n) [hyp];
      thus exists B.
          forall m n.
              dist
              (m * (dest_nadd x n + dest_nadd y n),
               n * (dest_nadd x m + dest_nadd y m)) <=
              B * (m + n)
      proof
        now [sufficient3]
          let B2 be num;
          assume forall m n. dist (m * dest_nadd y n,n * dest_nadd y m) <= B2 * (m + n) [hyp2];
          thus exists B.
              forall m n.
                  dist
                  (m * (dest_nadd x n + dest_nadd y n),
                   n * (dest_nadd x m + dest_nadd y m)) <=
                  B * (m + n)
          proof
            take B1 + B2;
            let m n be num;
            dist (m * dest_nadd x n,n * dest_nadd x m) <= B1 * (m + n) /\
            dist (m * dest_nadd y n,n * dest_nadd y m) <= B2 * (m + n) [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp2;
            dist (m * dest_nadd x n,n * dest_nadd x m) +
            dist (m * dest_nadd y n,n * dest_nadd y m) <=
            B1 * (m + n) + B2 * (m + n) [sufficient6] by MATCH_MP_TAC LE_ADD2, sufficient7;
            dist (m * dest_nadd x n,n * dest_nadd x m) +
            dist (m * dest_nadd y n,n * dest_nadd y m) <=
            (B1 + B2) * (m + n) [sufficient5] by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient6;
            dist
            (m * dest_nadd x n + m * dest_nadd y n,
             n * dest_nadd x m + n * dest_nadd y m) <=
            (B1 + B2) * (m + n) [sufficient4] by MATCH_MP_TAC (LE_IMP DIST_ADD2), sufficient5;
          qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB], hyp, hyp2, sufficient4;
        end;
      qed by X_CHOOSE_TAC `B2:num` (SPEC `y:nadd` NADD_CAUCHY), hyp, sufficient3;
    end;
  qed by X_CHOOSE_TAC `B1:num` (SPEC `x:nadd` NADD_CAUCHY), sufficient2;
qed by REWRITE_TAC [nadd_add; GSYM nadd_rep; is_nadd], sufficient;
|miz}));;

let NADD_ADD_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y' ==> (x ++ y === x' ++ y')`,
  ("@binding:realax.ml:531:4:NADD_ADD_WELLDEF:0", {miz|forall x x' y y'.
    nadd_eq x x' /\ nadd_eq y y'
    ==> nadd_eq (nadd_add x y) (nadd_add x' y')
proof
  let x x' y y' be nadd;
  (exists B. forall n. dist (dest_nadd x n,dest_nadd x' n) <= B) /\
  (exists B. forall n. dist (dest_nadd y n,dest_nadd y' n) <= B)
  ==> (exists B.
           forall n.
               dist
               (dest_nadd x n + dest_nadd y n,
                dest_nadd x' n + dest_nadd y' n) <=
               B) [sufficient]
  proof
    assume (exists B. forall n. dist (dest_nadd x n,dest_nadd x' n) <= B) /\
    (exists B. forall n. dist (dest_nadd y n,dest_nadd y' n) <= B) [given];
    consider B1 such that forall n. dist (dest_nadd x n,dest_nadd x' n) <= B1 [given_fact] by MESON_TAC, given;
    consider B2 such that forall n. dist (dest_nadd y n,dest_nadd y' n) <= B2 [given_fact2] by MESON_TAC, given;
    take B1 + B2;
    let n be num;
    dist (dest_nadd x n,dest_nadd x' n) <= B1 /\
    dist (dest_nadd y n,dest_nadd y' n) <= B2 [sufficient3] by ASM_REWRITE_TAC [], given_fact, given_fact2;
    dist (dest_nadd x n,dest_nadd x' n) +
    dist (dest_nadd y n,dest_nadd y' n) <=
    B1 + B2 [sufficient2] by MATCH_MP_TAC LE_ADD2, sufficient3;
  qed by MATCH_MP_TAC (LE_IMP DIST_ADD2), sufficient2;
qed by REWRITE_TAC [nadd_eq; NADD_ADD], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic properties of addition.                                             *)
(* ------------------------------------------------------------------------- *)

let NADD_ADD_SYM = Miz3_inline.prove
 (`!x y. (x ++ y) === (y ++ x)`,
  ("@binding:realax.ml:544:4:NADD_ADD_SYM:0", {miz|forall x y. nadd_eq (nadd_add x y) (nadd_add y x)
proof
  let x y be nadd;
  nadd_eq (mk_nadd (\n. dest_nadd x n + dest_nadd y n))
  (mk_nadd (\n. dest_nadd y n + dest_nadd x n)) [sufficient] by (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [ADD_SYM] THEN REWRITE_TAC [NADD_EQ_REFL]);
qed by REWRITE_TAC [nadd_add], sufficient;
|miz}));;

let NADD_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. (x ++ (y ++ z)) === ((x ++ y) ++ z)`,
  ("@binding:realax.ml:550:4:NADD_ADD_ASSOC:0", {miz|forall x y z.
    nadd_eq (nadd_add x (nadd_add y z)) (nadd_add (nadd_add x y) z)
proof
  let x y z be nadd;
qed by (ONCE_REWRITE_TAC [nadd_add] THEN REWRITE_TAC [NADD_ADD; ADD_ASSOC; NADD_EQ_REFL]);
|miz}));;

let NADD_ADD_LID = Miz3_inline.prove
 (`!x. (&0 ++ x) === x`,
  ("@binding:realax.ml:555:4:NADD_ADD_LID:0", {miz|forall x. nadd_eq (nadd_add (nadd_of_num 0) x) x
proof
  let x be nadd;
qed by REWRITE_TAC [nadd_eq; NADD_ADD; NADD_OF_NUM; MULT_CLAUSES; ADD_CLAUSES; DIST_REFL; LE_0];
|miz}));;

let NADD_ADD_LCANCEL = Miz3_inline.prove
 (`!x y z. (x ++ y) === (x ++ z) ==> y === z`,
  ("@binding:realax.ml:560:4:NADD_ADD_LCANCEL:0", {miz|forall x y z. nadd_eq (nadd_add x y) (nadd_add x z) ==> nadd_eq y z
proof
  let x y z be nadd;
qed by REWRITE_TAC [nadd_eq; NADD_ADD; DIST_LADD];
|miz}));;

let NADD_LE_ADD = Miz3_inline.prove
 (`!x y. x <<= (x ++ y)`,
  ("@binding:realax.ml:564:4:NADD_LE_ADD:0", {miz|forall x y. nadd_le x (nadd_add x y)
proof
  let x y be nadd;
  exists B.
      forall n. dest_nadd x n <= (dest_nadd x n + dest_nadd y n) + B [sufficient]
  proof
    take 0;
  qed by REWRITE_TAC [ADD_CLAUSES; LE_ADD];
qed by REWRITE_TAC [nadd_le; NADD_ADD], sufficient;
|miz}));;

let NADD_LE_EXISTS = Miz3_inline.prove
 (`!x y. x <<= y ==> ?d. y === x ++ d`,
  ("@binding:realax.ml:569:4:NADD_LE_EXISTS:0", {miz|forall x y. nadd_le x y ==> (exists d. nadd_eq y (nadd_add x d))
proof
  let x y be nadd;
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B)
  ==> (exists d. nadd_eq y (nadd_add x d)) [sufficient]
  proof
    now [sufficient2]
      let B be num;
      thus (forall n. dest_nadd x n <= dest_nadd y n + B)
      ==> (exists d. nadd_eq y (nadd_add x d))
      proof
        (exists d. forall n. dest_nadd y n + B = dest_nadd x n + d n)
        ==> (exists d. nadd_eq y (nadd_add x d)) [sufficient3]
        proof
          now [sufficient4]
            let d be num->num;
            assume forall n. dest_nadd x n + d n = dest_nadd y n + B [hyp];
            thus exists d. nadd_eq y (nadd_add x d)
            proof
              take mk_nadd d;
              exists B.
                  forall n.
                      dist (dest_nadd y n,dest_nadd x n + dest_nadd (mk_nadd d) n) <=
                      B [sufficient5]
              proof
                forall n.
                    dist (dest_nadd y n,dest_nadd x n + dest_nadd (mk_nadd d) n) <= B [sufficient6]
                proof
                  let n be num;
                  dest_nadd (mk_nadd d) = d [first]
                  proof
                    exists B. forall m n. dist (m * d n,n * d m) <= B * (m + n) [sufficient7]
                    proof
                      now [sufficient8]
                        let B1 be num;
                        assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B1 * (m + n) [hyp2];
                        thus exists B. forall m n. dist (m * d n,n * d m) <= B * (m + n)
                        proof
                          now [sufficient9]
                            let B2 be num;
                            assume forall m n. dist (m * dest_nadd y n,n * dest_nadd y m) <= B2 * (m + n) [hyp3];
                            thus exists B. forall m n. dist (m * d n,n * d m) <= B * (m + n)
                            proof
                              take B1 + B2 + B;
                              let m n be num;
                              dist (m * B,n * B) <= B * (m + n) [sufficient24] by (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM] THEN REWRITE_TAC [GSYM DIST_LMUL; DIST_ADDBOUND; LE_MULT_LCANCEL]), hyp, hyp2, hyp3;
                              dist (m * dest_nadd y n,n * dest_nadd y m) <= B2 * (m + n) /\
                              dist (m * B,n * B) <= B * (m + n) [sufficient23] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient24;
                              dist (m * dest_nadd y n,n * dest_nadd y m) <= B2 * (n + m) /\
                              dist (m * B,n * B) <= B * (n + m) [sufficient22] by ONCE_REWRITE_TAC [ADD_SYM], sufficient23;
                              dist (m * dest_nadd y n,n * dest_nadd y m) + dist (m * B,n * B) <=
                              B2 * (n + m) + B * (n + m) [sufficient21] by MATCH_MP_TAC LE_ADD2, sufficient22;
                              dist (m * dest_nadd y n,n * dest_nadd y m) + dist (m * B,n * B) <=
                              B * (n + m) + B2 * (n + m) [sufficient20] by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], hyp, hyp2, hyp3, sufficient21;
                              dist (m * dest_nadd y n,n * dest_nadd y m) + dist (m * B,n * B) <=
                              (B + B2) * (n + m) [sufficient19] by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient20;
                              dist (m * dest_nadd y n + m * B,n * dest_nadd y m + n * B) <=
                              (B + B2) * (n + m) [sufficient18] by MATCH_MP_TAC (LE_IMP DIST_ADD2), sufficient19;
                              dist (m * (dest_nadd y n + B),n * (dest_nadd y m + B)) <=
                              (B + B2) * (n + m) [sufficient17] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB], hyp, hyp2, hyp3, sufficient18;
                              dist (m * dest_nadd x n + m * d n,n * dest_nadd x m + n * d m) <=
                              (B + B2) * (n + m) [sufficient16] by ASM_REWRITE_TAC [GSYM LEFT_ADD_DISTRIB], hyp, hyp2, hyp3, sufficient17;
                              dist (m * d n + m * dest_nadd x n,n * d m + n * dest_nadd x m) <=
                              (B2 + B) * (m + n) [sufficient15] by ONCE_REWRITE_TAC [ADD_SYM], sufficient16;
                              dist (m * d n + m * dest_nadd x n,n * d m + n * dest_nadd x m) <=
                              (B2 + B) * (m + n) /\
                              dist (m * dest_nadd x n,n * dest_nadd x m) <= B1 * (m + n) [sufficient14] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient15;
                              dist (m * d n + m * dest_nadd x n,n * d m + n * dest_nadd x m) +
                              dist (m * dest_nadd x n,n * dest_nadd x m) <=
                              (B2 + B) * (m + n) + B1 * (m + n) [sufficient13] by MATCH_MP_TAC LE_ADD2, sufficient14;
                              dist (m * d n + m * dest_nadd x n,n * d m + n * dest_nadd x m) +
                              dist (m * dest_nadd x n,n * dest_nadd x m) <=
                              B1 * (m + n) + (B2 + B) * (m + n) [sufficient12] by GEN_REWRITE_TAC RAND_CONV [ADD_SYM], hyp, hyp2, hyp3, sufficient13;
                              dist (m * d n + m * dest_nadd x n,n * d m + n * dest_nadd x m) +
                              dist (m * dest_nadd x n,n * dest_nadd x m) <=
                              (B1 + B2 + B) * (m + n) [sufficient11] by ONCE_REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient12;
                              exists n' q.
                                  dist (m * d n + n',n * d m + q) + dist (n',q) <=
                                  (B1 + B2 + B) * (m + n) [sufficient10] by MAP_EVERY EXISTS_TAC
                                [`(m:num) * (dest_nadd:nadd->num->num) (x:nadd) (n:num)`;
                                `(n:num) * (dest_nadd:nadd->num->num) (x:nadd) (m:num)`], hyp, hyp2, hyp3, sufficient11;
                            qed by MATCH_MP_TAC (LE_IMP DIST_ADD2_REV), sufficient10;
                          end;
                        qed by X_CHOOSE_TAC `B2:num` (SPEC `y:nadd` NADD_CAUCHY), hyp, hyp2, sufficient9;
                      end;
                    qed by X_CHOOSE_TAC `B1:num` (SPEC `x:nadd` NADD_CAUCHY), hyp, sufficient8;
                  qed by REWRITE_TAC [GSYM nadd_rep; is_nadd], sufficient7;
                  dist (dest_nadd y n,dest_nadd x n + d n) <= B [second] by ASM_REWRITE_TAC [DIST_RADD_0; LE_REFL], hyp;
                qed by SUBGOAL_THEN
                  `(dest_nadd:nadd->num->num) ((mk_nadd:(num->num)->nadd) (d:num->num)) =
                (d:num->num)`
                  SUBST1_TAC, hyp, first, second;
              qed by EXISTS_TAC `B:num`, hyp, sufficient6;
            qed by REWRITE_TAC [nadd_eq; NADD_ADD], sufficient5;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `d:num->num` ((o) ASSUME_TAC GSYM)), sufficient4;
      qed by REWRITE_TAC [LE_EXISTS; SKOLEM_THM], sufficient3;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `B:num` MP_TAC), sufficient2;
qed by REWRITE_TAC [nadd_le], sufficient;
|miz}));;

let NADD_OF_NUM_ADD = Miz3_inline.prove
 (`!m n. &m ++ &n === &(m + n)`,
  ("@binding:realax.ml:597:4:NADD_OF_NUM_ADD:0", {miz|!m n. (nadd_eq (nadd_add (nadd_of_num m) (nadd_of_num n))
(nadd_of_num (m + n))) by REWRITE_TAC [nadd_eq; NADD_OF_NUM; NADD_ADD; RIGHT_ADD_DISTRIB; DIST_REFL; LE_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

override_interface ("**",`nadd_mul:nadd->nadd->nadd`);;

let nadd_mul = new_definition
  `x ** y = afn(\n. fn x (fn y n))`;;

let NADD_MUL = Miz3_inline.prove
 (`!x y. fn(x ** y) = \n. fn x (fn y n)`,
  ("@binding:realax.ml:611:4:NADD_MUL:0", {miz|forall x y.
    dest_nadd (nadd_mul x y) = (\n. dest_nadd x (dest_nadd y n))
proof
  let x y be nadd;
  exists B.
      forall m n.
          dist
          (m * dest_nadd x (dest_nadd y n),
           n * dest_nadd x (dest_nadd y m)) <=
          B * (m + n) [sufficient]
  proof
    now [sufficient2]
      let B be num;
      assume forall m n. dist (m * dest_nadd y n,n * dest_nadd y m) <= B * (m + n) [hyp];
      thus exists B.
          forall m n.
              dist
              (m * dest_nadd x (dest_nadd y n),
               n * dest_nadd x (dest_nadd y m)) <=
              B * (m + n)
      proof
        now [sufficient3]
          let C be num;
          assume forall m n. dist (dest_nadd x m,dest_nadd x n) <= C * dist (m,n) [hyp2];
          thus exists B.
              forall m n.
                  dist
                  (m * dest_nadd x (dest_nadd y n),
                   n * dest_nadd x (dest_nadd y m)) <=
                  B * (m + n)
          proof
            now [sufficient4]
              let D be num;
              assume forall m n. dist (dest_nadd x (m * n),m * dest_nadd x n) <= D * m + D [hyp3];
              thus exists B.
                  forall m n.
                      dist
                      (m * dest_nadd x (dest_nadd y n),
                       n * dest_nadd x (dest_nadd y m)) <=
                      B * (m + n)
              proof
                exists A B.
                    dist
                    (0 * dest_nadd x (dest_nadd y 0),0 * dest_nadd x (dest_nadd y 0)) =
                    0 /\
                    (forall m n.
                         dist
                         (m * dest_nadd x (dest_nadd y n),
                          n * dest_nadd x (dest_nadd y m)) <=
                         A * (m + n) + B) [sufficient5]
                proof
                  exists A B.
                      forall m n.
                          dist
                          (m * dest_nadd x (dest_nadd y n),
                           n * dest_nadd x (dest_nadd y m)) <=
                          A * (m + n) + B [sufficient6]
                  proof
                    forall m n.
                        dist
                        (m * dest_nadd x (dest_nadd y n),n * dest_nadd x (dest_nadd y m)) <=
                        (D + C * B) * (m + n) + D + D [sufficient7]
                    proof
                      let m n be num;
                      exists n'.
                          dist
                          (m * dest_nadd x (dest_nadd y n),n * dest_nadd x (dest_nadd y m)) <=
                          n' /\
                          n' <= (D + C * B) * (m + n) + D + D [sufficient8]
                      proof
                        take (D * m + D) + (D * n + D) + C * B * (m + n);
                        thus dist (m * dest_nadd x (dest_nadd y n),n * dest_nadd x (dest_nadd y m)) <=
                        (D * m + D) + (D * n + D) + C * B * (m + n)
                        proof
                          exists n'.
                              dist (m * dest_nadd x (dest_nadd y n),n') +
                              dist (n',n * dest_nadd x (dest_nadd y m)) <=
                              (D * m + D) + (D * n + D) + C * B * (m + n) [sufficient10]
                          proof
                            take dest_nadd x (m * dest_nadd y n);
                            dist (m * dest_nadd x (dest_nadd y n),dest_nadd x (m * dest_nadd y n)) <=
                            D * m + D /\
                            dist (dest_nadd x (m * dest_nadd y n),n * dest_nadd x (dest_nadd y m)) <=
                            (D * n + D) + C * B * (m + n) [sufficient11]
                            proof
                              dist (dest_nadd x (m * dest_nadd y n),m * dest_nadd x (dest_nadd y n)) <=
                              D * m + D /\
                              dist (n * dest_nadd x (dest_nadd y m),dest_nadd x (m * dest_nadd y n)) <=
                              (D * n + D) + C * B * (m + n) [sufficient12]
                              proof
                                dist (n * dest_nadd x (dest_nadd y m),dest_nadd x (m * dest_nadd y n)) <=
                                (D * n + D) + C * B * (m + n) [sufficient13]
                                proof
                                  exists n'.
                                      dist (n * dest_nadd x (dest_nadd y m),n') +
                                      dist (n',dest_nadd x (m * dest_nadd y n)) <=
                                      (D * n + D) + C * B * (m + n) [sufficient14]
                                  proof
                                    take dest_nadd x (n * dest_nadd y m);
                                    dist (n * dest_nadd x (dest_nadd y m),dest_nadd x (n * dest_nadd y m)) <=
                                    D * n + D /\
                                    dist (dest_nadd x (n * dest_nadd y m),dest_nadd x (m * dest_nadd y n)) <=
                                    C * B * (m + n) [sufficient15]
                                    proof
                                      dist (dest_nadd x (n * dest_nadd y m),n * dest_nadd x (dest_nadd y m)) <=
                                      D * n + D /\
                                      dist (dest_nadd x (m * dest_nadd y n),dest_nadd x (n * dest_nadd y m)) <=
                                      C * B * (m + n) [sufficient16]
                                      proof
                                        dist (dest_nadd x (m * dest_nadd y n),dest_nadd x (n * dest_nadd y m)) <=
                                        C * B * (m + n) [sufficient17]
                                        proof
                                          exists n'.
                                              dist
                                              (dest_nadd x (m * dest_nadd y n),dest_nadd x (n * dest_nadd y m)) <=
                                              n' /\
                                              n' <= C * B * (m + n) [sufficient18]
                                          proof
                                            take C * dist (m * dest_nadd y n,n * dest_nadd y m);
                                          qed by ASM_REWRITE_TAC [LE_MULT_LCANCEL], hyp, hyp2;
                                        qed by MATCH_MP_TAC LE_TRANS, sufficient18;
                                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient17;
                                    qed by ONCE_REWRITE_TAC [DIST_SYM], sufficient16;
                                  qed by MATCH_MP_TAC LE_ADD2, sufficient15;
                                qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient14;
                              qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient13;
                            qed by ONCE_REWRITE_TAC [DIST_SYM], sufficient12;
                          qed by MATCH_MP_TAC LE_ADD2, sufficient11;
                        qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient10;
                        thus (D * m + D) + (D * n + D) + C * B * (m + n) <=
                        (D + C * B) * (m + n) + D + D
                        proof
                          (D * m + D) + (D * n + D) + C * B * (m + n) =
                          (D + C * B) * (m + n) + D + D [sufficient9] by REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_ASSOC; ADD_AC];
                        qed by MATCH_MP_TAC EQ_IMP_LE, sufficient9;
                      end;
                    qed by MATCH_MP_TAC LE_TRANS, sufficient8;
                  qed by MAP_EVERY EXISTS_TAC [`D + C * B`; `D + D`], hyp, hyp2, hyp3, sufficient7;
                qed by REWRITE_TAC [MULT_CLAUSES; DIST_REFL], sufficient6;
              qed by MATCH_MP_TAC BOUNDS_NOTZERO, sufficient5;
            end;
          qed by X_CHOOSE_TAC `D:num`
            (SPEC `x:nadd` NADD_MULTIPLICATIVE), hyp, hyp2, sufficient4;
        end;
      qed by X_CHOOSE_TAC `C:num` (SPEC `x:nadd` NADD_DIST), hyp, sufficient3;
    end;
  qed by X_CHOOSE_TAC `B:num` (SPEC `y:nadd` NADD_CAUCHY), sufficient2;
qed by REWRITE_TAC [nadd_mul; GSYM nadd_rep; is_nadd], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Properties of multiplication.                                             *)
(* ------------------------------------------------------------------------- *)

let NADD_MUL_SYM = Miz3_inline.prove
 (`!x y. (x ** y) === (y ** x)`,
  ("@binding:realax.ml:641:4:NADD_MUL_SYM:0", {miz|forall x y. nadd_eq (nadd_mul x y) (nadd_mul y x)
proof
  let x y be nadd;
  exists B.
      forall n.
          dist (dest_nadd x (dest_nadd y n),dest_nadd y (dest_nadd x n)) <=
          B [sufficient]
  proof
    now [sufficient2]
      let A1 be num;
      thus (exists B.
           forall n.
               dist
               (n * dest_nadd x (dest_nadd y n),
                dest_nadd x n * dest_nadd y n) <=
               A1 * n + B)
      ==> (exists B.
               forall n.
                   dist
                   (dest_nadd x (dest_nadd y n),dest_nadd y (dest_nadd x n)) <=
                   B)
      proof
        assume exists B.
            forall n.
                dist
                (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
                A1 * n + B [given];
        consider B1 such that forall n.
            dist
            (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
            A1 * n + B1 [given_fact] by MESON_TAC, given;
        now [sufficient3]
          let A2 be num;
          thus (exists B.
               forall n.
                   dist
                   (n * dest_nadd y (dest_nadd x n),
                    dest_nadd y n * dest_nadd x n) <=
                   A2 * n + B)
          ==> (exists B.
                   forall n.
                       dist
                       (dest_nadd x (dest_nadd y n),dest_nadd y (dest_nadd x n)) <=
                       B)
          proof
            assume exists B.
                forall n.
                    dist
                    (n * dest_nadd y (dest_nadd x n),dest_nadd y n * dest_nadd x n) <=
                    A2 * n + B [given2];
            consider B2 such that forall n.
                dist
                (n * dest_nadd y (dest_nadd x n),dest_nadd y n * dest_nadd x n) <=
                A2 * n + B2 [given_fact2] by MESON_TAC, given2;
            exists A B.
                forall n.
                    n *
                    dist (dest_nadd x (dest_nadd y n),dest_nadd y (dest_nadd x n)) <=
                    A * n + B [sufficient4]
            proof
              exists A B.
                  forall n.
                      dist
                      (n * dest_nadd x (dest_nadd y n),
                       n * dest_nadd y (dest_nadd x n)) <=
                      A * n + B [sufficient5]
              proof
                forall n.
                    dist
                    (n * dest_nadd x (dest_nadd y n),n * dest_nadd y (dest_nadd x n)) <=
                    (A1 + A2) * n + B1 + B2 [sufficient6]
                proof
                  let n be num;
                  dist (n * dest_nadd x (dest_nadd y n),n * dest_nadd y (dest_nadd x n)) <=
                  (A1 * n + A2 * n) + B1 + B2 [sufficient7]
                  proof
                    dist (n * dest_nadd x (dest_nadd y n),n * dest_nadd y (dest_nadd x n)) <=
                    (A1 * n + B1) + A2 * n + B2 [sufficient8]
                    proof
                      exists n'.
                          dist (n * dest_nadd x (dest_nadd y n),n') +
                          dist (n',n * dest_nadd y (dest_nadd x n)) <=
                          (A1 * n + B1) + A2 * n + B2 [sufficient9]
                      proof
                        take dest_nadd x n * dest_nadd y n;
                        dist (n * dest_nadd y (dest_nadd x n),dest_nadd x n * dest_nadd y n) <=
                        A2 * n + B2 [sufficient12] by (GEN_REWRITE_TAC ((o) LAND_CONV (funpow 2 RAND_CONV)) [MULT_SYM] THEN ASM_REWRITE_TAC []), given_fact, given_fact2;
                        dist (dest_nadd x n * dest_nadd y n,n * dest_nadd y (dest_nadd x n)) <=
                        A2 * n + B2 [sufficient11] by ONCE_REWRITE_TAC [DIST_SYM], sufficient12;
                        dist (n * dest_nadd x (dest_nadd y n),dest_nadd x n * dest_nadd y n) <=
                        A1 * n + B1 /\
                        dist (dest_nadd x n * dest_nadd y n,n * dest_nadd y (dest_nadd x n)) <=
                        A2 * n + B2 [sufficient10] by ASM_REWRITE_TAC [], given_fact, given_fact2, sufficient11;
                      qed by MATCH_MP_TAC LE_ADD2, sufficient10;
                    qed by MATCH_MP_TAC (LE_IMP DIST_TRIANGLE), sufficient9;
                  qed by ONCE_REWRITE_TAC
                    [AC ADD_AC `(a + b) + (c + d) = (a + c) + (b + d)`], sufficient8;
                qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient7;
              qed by MAP_EVERY EXISTS_TAC [`A1 + A2`; `B1 + B2`], given_fact, given_fact2, sufficient6;
            qed by REWRITE_TAC [DIST_LMUL], sufficient5;
          qed by REWRITE_TAC [BOUNDS_DIVIDED], sufficient4;
        end;
      qed by X_CHOOSE_THEN `A2:num` MP_TAC
        (SPECL [`y:nadd`; `x:nadd`] NADD_ALTMUL), given_fact, sufficient3;
    end;
  qed by X_CHOOSE_THEN `A1:num` MP_TAC
    (SPECL [`x:nadd`; `y:nadd`] NADD_ALTMUL), sufficient2;
qed by REWRITE_TAC [nadd_eq; NADD_MUL], sufficient;
|miz}));;

let NADD_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. (x ** (y ** z)) === ((x ** y) ** z)`,
  ("@binding:realax.ml:658:4:NADD_MUL_ASSOC:0", {miz|forall x y z.
    nadd_eq (nadd_mul x (nadd_mul y z)) (nadd_mul (nadd_mul x y) z)
proof
  let x y z be nadd;
qed by (ONCE_REWRITE_TAC [nadd_mul] THEN REWRITE_TAC [NADD_MUL; NADD_EQ_REFL]);
|miz}));;

let NADD_MUL_LID = Miz3_inline.prove
 (`!x. (&1 ** x) === x`,
  ("@binding:realax.ml:663:4:NADD_MUL_LID:0", {miz|forall x. nadd_eq (nadd_mul (nadd_of_num 1) x) x by REWRITE_TAC [NADD_OF_NUM; nadd_mul; MULT_CLAUSES; nadd_abs; NADD_EQ_REFL; ETA_AX];
|miz}));;

let NADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. x ** (y ++ z) === (x ** y) ++ (x ** z)`,
  ("@binding:realax.ml:668:4:NADD_LDISTRIB:0", {miz|forall x y z.
    nadd_eq (nadd_mul x (nadd_add y z))
    (nadd_add (nadd_mul x y) (nadd_mul x z))
proof
  let x y z be nadd;
  exists B.
      forall n.
          dist
          (dest_nadd (nadd_mul x (nadd_add y z)) n,
           dest_nadd (nadd_add (nadd_mul x y) (nadd_mul x z)) n) <=
          B [sufficient]
  proof
    exists B.
        forall n.
            dist
            (dest_nadd x (dest_nadd y n + dest_nadd z n),
             dest_nadd x (dest_nadd y n) + dest_nadd x (dest_nadd z n)) <=
            B [sufficient2]
    proof
      now [sufficient3]
        let B be num;
        assume forall m n.
            dist (dest_nadd x (m + n),dest_nadd x m + dest_nadd x n) <= B [hyp];
        thus exists B.
            forall n.
                dist
                (dest_nadd x (dest_nadd y n + dest_nadd z n),
                 dest_nadd x (dest_nadd y n) + dest_nadd x (dest_nadd z n)) <=
                B by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), hyp;
      end;
    qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_ADDITIVE), sufficient3;
  qed by REWRITE_TAC [NADD_ADD; NADD_MUL], sufficient2;
qed by REWRITE_TAC [nadd_eq], sufficient;
|miz}));;

let NADD_MUL_WELLDEF_LEMMA = Miz3_inline.prove
 (`!x y y'. y === y' ==> (x ** y) === (x ** y')`,
  ("@binding:realax.ml:675:4:NADD_MUL_WELLDEF_LEMMA:0", {miz|forall x y y'. nadd_eq y y' ==> nadd_eq (nadd_mul x y) (nadd_mul x y')
proof
  let x y y' be nadd;
  (exists B. forall n. dist (dest_nadd y n,dest_nadd y' n) <= B)
  ==> (exists B.
           forall n.
               dist
               (dest_nadd x (dest_nadd y n),dest_nadd x (dest_nadd y' n)) <=
               B) [sufficient]
  proof
    assume exists B. forall n. dist (dest_nadd y n,dest_nadd y' n) <= B [given];
    consider B1 such that forall n. dist (dest_nadd y n,dest_nadd y' n) <= B1 [given_fact] by MESON_TAC, given;
    now [sufficient2]
      let B2 be num;
      assume forall m n. dist (dest_nadd x m,dest_nadd x n) <= B2 * dist (m,n) [hyp];
      thus exists B.
          forall n.
              dist (dest_nadd x (dest_nadd y n),dest_nadd x (dest_nadd y' n)) <=
              B
      proof
        take B2 * B1;
        let n be num;
        exists n'.
            dist (dest_nadd x (dest_nadd y n),dest_nadd x (dest_nadd y' n)) <=
            n' /\
            n' <= B2 * B1 [sufficient3]
        proof
          take B2 * dist (dest_nadd y n,dest_nadd y' n);
        qed by ASM_REWRITE_TAC [LE_MULT_LCANCEL], given_fact, hyp;
      qed by MATCH_MP_TAC LE_TRANS, sufficient3;
    end;
  qed by X_CHOOSE_TAC `B2:num` (SPEC `x:nadd` NADD_DIST), given_fact, sufficient2;
qed by REWRITE_TAC [nadd_eq; NADD_MUL], sufficient;
|miz}));;

let NADD_MUL_WELLDEF = Miz3_inline.prove
 (`!x x' y y'. x === x' /\ y === y'
               ==> (x ** y) === (x' ** y')`,
  ("@binding:realax.ml:685:4:NADD_MUL_WELLDEF:0", {miz|forall x x' y y'.
    nadd_eq x x' /\ nadd_eq y y'
    ==> nadd_eq (nadd_mul x y) (nadd_mul x' y')
proof
  let x x' y y' be nadd;
  assume nadd_eq x x' /\ nadd_eq y y' [hyp];
  exists y''. nadd_eq (nadd_mul x y) y'' /\ nadd_eq y'' (nadd_mul x' y') [sufficient]
  proof
    take nadd_mul x' y;
    thus nadd_eq (nadd_mul x y) (nadd_mul x' y)
    proof
      exists y'. nadd_eq (nadd_mul x y) y' /\ nadd_eq y' (nadd_mul x' y) [sufficient2]
      proof
        take nadd_mul y x';
        nadd_eq (nadd_mul x y) (nadd_mul y x') [sufficient3]
        proof
          exists y'. nadd_eq (nadd_mul x y) y' /\ nadd_eq y' (nadd_mul y x') [sufficient4]
          proof
            take nadd_mul y x;
            nadd_eq (nadd_mul y x) (nadd_mul y x') [sufficient5] by MATCH_MP_TAC NADD_MUL_WELLDEF_LEMMA, hyp;
          qed by REWRITE_TAC [NADD_MUL_SYM], sufficient5;
        qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient4;
      qed by REWRITE_TAC [NADD_MUL_SYM], sufficient3;
    qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient2;
    thus nadd_eq (nadd_mul x' y) (nadd_mul x' y') by MATCH_MP_TAC NADD_MUL_WELLDEF_LEMMA, hyp;
  end;
qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient;
|miz}));;

let NADD_OF_NUM_MUL = Miz3_inline.prove
 (`!m n. &m ** &n === &(m * n)`,
  ("@binding:realax.ml:695:4:NADD_OF_NUM_MUL:0", {miz|!m n. (nadd_eq (nadd_mul (nadd_of_num m) (nadd_of_num n))
(nadd_of_num (m * n))) by REWRITE_TAC [nadd_eq; NADD_OF_NUM; NADD_MUL; MULT_ASSOC; DIST_REFL; LE_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few handy lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let NADD_LE_0 = Miz3_inline.prove
 (`!x. &0 <<= x`,
  ("@binding:realax.ml:704:4:NADD_LE_0:0", {miz|forall x. nadd_le (nadd_of_num 0) x
proof
  let x be nadd;
qed by REWRITE_TAC [nadd_le; NADD_OF_NUM; MULT_CLAUSES; LE_0];
|miz}));;

let NADD_EQ_IMP_LE = Miz3_inline.prove
 (`!x y. x === y ==> x <<= y`,
  ("@binding:realax.ml:709:4:NADD_EQ_IMP_LE:0", {miz|forall x y. nadd_eq x y ==> nadd_le x y
proof
  let x y be nadd;
  (exists B.
       forall n.
           dest_nadd x n <= dest_nadd y n + B /\
           dest_nadd y n <= dest_nadd x n + B)
  ==> (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) [sufficient]
  proof
    assume exists B.
        forall n.
            dest_nadd x n <= dest_nadd y n + B /\
            dest_nadd y n <= dest_nadd x n + B [given];
    consider B such that forall n.
        dest_nadd x n <= dest_nadd y n + B /\
        dest_nadd y n <= dest_nadd x n + B [given_fact] by MESON_TAC, given;
  qed by (EXISTS_TAC `B:num` THEN ASM_REWRITE_TAC []), given_fact;
qed by REWRITE_TAC [nadd_eq; nadd_le; DIST_LE_CASES], sufficient;
|miz}));;

let NADD_LE_LMUL = Miz3_inline.prove
 (`!x y z. y <<= z ==> (x ** y) <<= (x ** z)`,
  ("@binding:realax.ml:716:4:NADD_LE_LMUL:0", {miz|forall x y z. nadd_le y z ==> nadd_le (nadd_mul x y) (nadd_mul x z)
proof
  let x y z be nadd;
  now [sufficient]
    let d be nadd;
    assume nadd_eq z (nadd_add y d) [hyp];
    thus nadd_le (nadd_mul x y) (nadd_mul x z)
    proof
      exists y'. nadd_le (nadd_mul x y) y' /\ nadd_le y' (nadd_mul x z) [sufficient2]
      proof
        take nadd_add (nadd_mul x y) (nadd_mul x d);
        nadd_le (nadd_add (nadd_mul x y) (nadd_mul x d)) (nadd_mul x z) [sufficient3]
        proof
          nadd_eq (nadd_add (nadd_mul x y) (nadd_mul x d)) (nadd_mul x z) [sufficient4]
          proof
            exists y'.
                nadd_eq (nadd_add (nadd_mul x y) (nadd_mul x d)) y' /\
                nadd_eq y' (nadd_mul x z) [sufficient5]
            proof
              take nadd_mul x (nadd_add y d);
              nadd_eq x x /\ nadd_eq z (nadd_add y d) [sufficient8] by ASM_REWRITE_TAC [NADD_EQ_REFL], hyp;
              nadd_eq (nadd_mul x z) (nadd_mul x (nadd_add y d)) [sufficient7] by MATCH_MP_TAC NADD_MUL_WELLDEF, sufficient8;
              nadd_eq (nadd_mul x (nadd_add y d))
              (nadd_add (nadd_mul x y) (nadd_mul x d)) /\
              nadd_eq (nadd_mul x z) (nadd_mul x (nadd_add y d)) [sufficient6] by REWRITE_TAC [NADD_LDISTRIB], sufficient7;
            qed by ONCE_REWRITE_TAC [NADD_EQ_SYM], sufficient6;
          qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient5;
        qed by MATCH_MP_TAC NADD_EQ_IMP_LE, sufficient4;
      qed by REWRITE_TAC [NADD_LE_ADD], sufficient3;
    qed by MATCH_MP_TAC NADD_LE_TRANS, sufficient2;
  end;
qed by DISCH_THEN
  ((o) (X_CHOOSE_TAC `d:nadd`) (MATCH_MP NADD_LE_EXISTS)), sufficient;
|miz}));;

let NADD_LE_RMUL = Miz3_inline.prove
 (`!x y z. x <<= y ==> (x ** z) <<= (y ** z)`,
  ("@binding:realax.ml:730:4:NADD_LE_RMUL:0", {miz|forall x y z. nadd_le x y ==> nadd_le (nadd_mul x z) (nadd_mul y z) by MESON_TAC [NADD_LE_LMUL; NADD_LE_WELLDEF; NADD_MUL_SYM];
|miz}));;

let NADD_LE_RADD = Miz3_inline.prove
 (`!x y z. x ++ z <<= y ++ z <=> x <<= y`,
  ("@binding:realax.ml:734:4:NADD_LE_RADD:0", {miz|forall x y z. nadd_le (nadd_add x z) (nadd_add y z) <=> nadd_le x y
proof
  let x y z be nadd;
  (exists B. forall n. dest_nadd x n <= B + dest_nadd y n) <=>
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) [sufficient3] by (GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) RAND_CONV)
    [ADD_SYM] THEN REFL_TAC);
  (exists B.
       forall n.
           dest_nadd x n + dest_nadd z n <=
           B + dest_nadd y n + dest_nadd z n) <=>
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) [sufficient2] by REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL], sufficient3;
  (exists B.
       forall n.
           dest_nadd x n + dest_nadd z n <=
           (dest_nadd y n + dest_nadd z n) + B) <=>
  (exists B. forall n. dest_nadd x n <= dest_nadd y n + B) [sufficient] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) RAND_CONV)
    [ADD_SYM], sufficient2;
qed by REWRITE_TAC [nadd_le; NADD_ADD], sufficient;
|miz}));;

let NADD_LE_LADD = Miz3_inline.prove
 (`!x y z. x ++ y <<= x ++ z <=> y <<= z`,
  ("@binding:realax.ml:743:4:NADD_LE_LADD:0", {miz|forall x y z. nadd_le (nadd_add x y) (nadd_add x z) <=> nadd_le y z by MESON_TAC [NADD_LE_RADD; NADD_ADD_SYM; NADD_LE_WELLDEF];
|miz}));;

let NADD_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x ++ y) ** z === x ** z ++ y ** z`,
  ("@binding:realax.ml:747:4:NADD_RDISTRIB:0", {miz|forall x y z.
    nadd_eq (nadd_mul (nadd_add x y) z)
    (nadd_add (nadd_mul x z) (nadd_mul y z)) by MESON_TAC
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
  ("@binding:realax.ml:756:4:NADD_ARCH_MULT:0", {miz|!x k. (~nadd_eq x (nadd_of_num 0)
==> (exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x)))
proof
  let x be nadd;
  let k be num;
  (forall B.
       ~(forall n. dist (dest_nadd x n,dest_nadd (nadd_of_num 0) n) <= B))
  ==> (exists N B.
           forall n.
               dest_nadd (nadd_of_num k) n <=
               dest_nadd (nadd_mul (nadd_of_num N) x) n + B) [sufficient]
  proof
    now [sufficient2]
      let B be num;
      assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B * (m + n) [hyp];
      thus (forall B.
           ~(forall n. dist (dest_nadd x n,dest_nadd (nadd_of_num 0) n) <= B))
      ==> (exists N B.
               forall n.
                   dest_nadd (nadd_of_num k) n <=
                   dest_nadd (nadd_mul (nadd_of_num N) x) n + B)
      proof
        ~(forall n. dist (dest_nadd x n,dest_nadd (nadd_of_num 0) n) <= B + k)
        ==> (exists N B.
                 forall n.
                     dest_nadd (nadd_of_num k) n <=
                     dest_nadd (nadd_mul (nadd_of_num N) x) n + B) [sufficient3]
        proof
          (exists n. ~(dist (dest_nadd x n,0 * n) <= B + k))
          ==> (exists N B.
                   forall n.
                       k * n <= dest_nadd (nadd_mul (nadd_of_num N) x) n + B) [sufficient4]
          proof
            (exists n. B + k < dest_nadd x n)
            ==> (exists N B.
                     forall n.
                         k * n <= dest_nadd (nadd_mul (nadd_of_num N) x) n + B) [sufficient5]
            proof
              assume exists n. B + k < dest_nadd x n [given];
              consider N such that B + k < dest_nadd x N [given_fact] by MESON_TAC, given;
              forall n. k * n <= dest_nadd (nadd_mul (nadd_of_num N) x) n + B * N [sufficient6]
              proof
                now [sufficient7]
                  let i be num;
                  thus k * i <= dest_nadd (nadd_mul (nadd_of_num N) x) i + B * N
                  proof
                    k * i <= N * dest_nadd x i + B * N [sufficient8]
                    proof
                      exists p. k * i + p <= (N * dest_nadd x i + B * N) + p [sufficient9]
                      proof
                        take B * i;
                        k * i + B * i <= N * dest_nadd x i + B * (N + i) [sufficient10]
                        proof
                          exists n. k * i + B * i <= n /\ n <= N * dest_nadd x i + B * (N + i) [sufficient11]
                          proof
                            take i * dest_nadd x N;
                            now [sufficient12]
                              assume forall m n.
                                  m * dest_nadd x n <= n * dest_nadd x m + B * (m + n) /\
                                  n * dest_nadd x m <= m * dest_nadd x n + B * (m + n) [hyp2];
                              thus k * i + B * i <= i * dest_nadd x N /\
                              i * dest_nadd x N <= N * dest_nadd x i + B * (N + i)
                              proof
                                k + B < dest_nadd x N [sufficient18] by (ONCE_REWRITE_TAC [ADD_SYM] THEN FIRST_ASSUM ACCEPT_TAC), hyp2, given_fact;
                                k + B <= dest_nadd x N [sufficient17] by MATCH_MP_TAC LT_IMP_LE, sufficient18;
                                k + B <= dest_nadd x N \/ i = 0 [sufficient16] by DISJ1_TAC, hyp2, given_fact, sufficient17;
                                (k + B) * i <= dest_nadd x N * i [sufficient15] by REWRITE_TAC [LE_MULT_RCANCEL], sufficient16;
                                (k + B) * i <= i * dest_nadd x N [sufficient14] by GEN_REWRITE_TAC RAND_CONV [MULT_SYM], hyp2, given_fact, sufficient15;
                                k * i + B * i <= i * dest_nadd x N [sufficient13] by REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB], sufficient14;
                              qed by ASM_REWRITE_TAC [], hyp2, given_fact, sufficient13;
                            end;
                          qed by RULE_ASSUM_TAC (REWRITE_RULE [DIST_LE_CASES]), hyp, given_fact, sufficient12;
                        qed by MATCH_MP_TAC LE_TRANS, sufficient11;
                      qed by REWRITE_TAC [GSYM ADD_ASSOC; GSYM LEFT_ADD_DISTRIB], sufficient10;
                    qed by MATCH_MP_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_ADD_RCANCEL)))), sufficient9;
                  qed by REWRITE_TAC [NADD_MUL; NADD_OF_NUM], sufficient8;
                end;
              qed by X_GEN_TAC `i:num`, hyp, given_fact, sufficient7;
            qed by MAP_EVERY EXISTS_TAC [`N:num`; `B * N`], hyp, given_fact, sufficient6;
          qed by REWRITE_TAC [MULT_CLAUSES; DIST_RZERO; NOT_LE], sufficient5;
        qed by REWRITE_TAC [NOT_FORALL_THM; NADD_OF_NUM], sufficient4;
      qed by DISCH_THEN ((o) MP_TAC (SPEC `B + k`)), hyp, sufficient3;
    end;
  qed by X_CHOOSE_TAC `B:num` (SPEC `x:nadd` NADD_CAUCHY), sufficient2;
qed by REWRITE_TAC [nadd_eq; nadd_le; NOT_EXISTS_THM], sufficient;
|miz}));;

let NADD_ARCH_ZERO = Miz3_inline.prove
 (`!x k. (!n. &n ** x <<= k) ==> (x === &0)`,
  ("@binding:realax.ml:777:4:NADD_ARCH_ZERO:0", {miz|forall x k.
    (forall n. nadd_le (nadd_mul (nadd_of_num n) x) k)
    ==> nadd_eq x (nadd_of_num 0)
proof
  let x k be nadd;
  ~nadd_eq x (nadd_of_num 0)
  ==> ~(forall n. nadd_le (nadd_mul (nadd_of_num n) x) k) [sufficient]
  proof
    assume ~nadd_eq x (nadd_of_num 0) [hyp];
    exists n. ~nadd_le (nadd_mul (nadd_of_num n) x) k [sufficient2]
    proof
      now [sufficient3]
        let p be num;
        assume nadd_le k (nadd_of_num p) [hyp2];
        thus exists n. ~nadd_le (nadd_mul (nadd_of_num n) x) k
        proof
          forall k.
              exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x) [fact] by MATCH_MP NADD_ARCH_MULT, hyp;
          (forall k.
               exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x))
          ==> (exists n. ~nadd_le (nadd_mul (nadd_of_num n) x) k) [sufficient4]
          proof
            now [sufficient5]
              let N be num;
              assume nadd_le (nadd_of_num p) (nadd_mul (nadd_of_num N) x) [hyp3];
              thus exists n. ~nadd_le (nadd_mul (nadd_of_num n) x) k
              proof
                take N + 1;
                now [sufficient6]
                  assume nadd_le (nadd_mul (nadd_of_num (N + 1)) x) k [hyp4];
                  thus false
                  proof
                    ~nadd_eq x (nadd_of_num 0) ==> false [sufficient7]
                    proof
                      nadd_le x (nadd_of_num 0) [sufficient8]
                      proof
                        exists z. nadd_le (nadd_add x z) (nadd_add (nadd_of_num 0) z) [sufficient9]
                        proof
                          take nadd_mul (nadd_of_num N) x;
                          exists y.
                              nadd_le (nadd_add x (nadd_mul (nadd_of_num N) x)) y /\
                              nadd_le y (nadd_add (nadd_of_num 0) (nadd_mul (nadd_of_num N) x)) [sufficient10]
                          proof
                            take k;
                            thus nadd_le (nadd_add x (nadd_mul (nadd_of_num N) x)) k
                            proof
                              nadd_eq (nadd_mul (nadd_of_num (N + 1)) x)
                              (nadd_add x (nadd_mul (nadd_of_num N) x)) [first]
                              proof
                                nadd_eq (nadd_mul (nadd_of_num (1 + N)) x)
                                (nadd_add x (nadd_mul (nadd_of_num N) x)) [sufficient11]
                                proof
                                  exists y.
                                      nadd_eq (nadd_mul (nadd_of_num (1 + N)) x) y /\
                                      nadd_eq y (nadd_add x (nadd_mul (nadd_of_num N) x)) [sufficient12]
                                  proof
                                    take nadd_add (nadd_mul (nadd_of_num 1) x) (nadd_mul (nadd_of_num N) x);
                                    thus nadd_eq (nadd_mul (nadd_of_num (1 + N)) x)
                                    (nadd_add (nadd_mul (nadd_of_num 1) x) (nadd_mul (nadd_of_num N) x))
                                    proof
                                      exists y.
                                          nadd_eq (nadd_mul (nadd_of_num (1 + N)) x) y /\
                                          nadd_eq y
                                          (nadd_add (nadd_mul (nadd_of_num 1) x)
                                          (nadd_mul (nadd_of_num N) x)) [sufficient13]
                                      proof
                                        take nadd_mul (nadd_add (nadd_of_num 1) (nadd_of_num N)) x;
                                        thus nadd_eq (nadd_mul (nadd_of_num (1 + N)) x)
                                        (nadd_mul (nadd_add (nadd_of_num 1) (nadd_of_num N)) x) by MESON_TAC [NADD_OF_NUM_ADD; NADD_MUL_WELLDEF; NADD_EQ_REFL; NADD_EQ_SYM], hyp2, hyp3, hyp4;
                                        thus nadd_eq (nadd_mul (nadd_add (nadd_of_num 1) (nadd_of_num N)) x)
                                        (nadd_add (nadd_mul (nadd_of_num 1) x) (nadd_mul (nadd_of_num N) x)) by MESON_TAC [NADD_RDISTRIB; NADD_MUL_SYM; NADD_EQ_SYM; NADD_EQ_TRANS], hyp2, hyp3, hyp4;
                                      end;
                                    qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient13;
                                    thus nadd_eq
                                    (nadd_add (nadd_mul (nadd_of_num 1) x) (nadd_mul (nadd_of_num N) x))
                                    (nadd_add x (nadd_mul (nadd_of_num N) x)) by MESON_TAC [NADD_ADD_WELLDEF; NADD_EQ_REFL; NADD_MUL_LID], hyp2, hyp3, hyp4;
                                  end;
                                qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient12;
                              qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient11;
                              nadd_eq (nadd_mul (nadd_of_num (N + 1)) x)
                              (nadd_add x (nadd_mul (nadd_of_num N) x))
                              ==> nadd_le (nadd_add x (nadd_mul (nadd_of_num N) x)) k [second] by ASM_MESON_TAC [NADD_LE_WELLDEF; NADD_EQ_REFL], hyp2, hyp3, hyp4;
                            qed by SUBGOAL_THEN
                              `(nadd_eq:nadd->nadd->bool)
                            ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) ((N:num) + 1))
                            (x:nadd))
                            ((nadd_add:nadd->nadd->nadd) (x:nadd)
                            ((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (N:num)) (x:nadd)))`
                              MP_TAC, hyp2, hyp3, hyp4, first, second;
                            thus nadd_le k (nadd_add (nadd_of_num 0) (nadd_mul (nadd_of_num N) x)) by ASM_MESON_TAC [NADD_LE_TRANS; NADD_LE_WELLDEF; NADD_EQ_REFL; NADD_ADD_LID], hyp2, hyp3, hyp4;
                          end;
                        qed by MATCH_MP_TAC NADD_LE_TRANS, sufficient10;
                      qed by MATCH_MP_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL NADD_LE_RADD)))), sufficient9;
                    qed by REWRITE_TAC [GSYM NADD_LE_ANTISYM; NADD_LE_0], sufficient8;
                  qed by MATCH_MP_TAC, sufficient7, hyp;
                end;
              qed by DISCH_TAC, hyp, hyp2, hyp3, sufficient6;
            end;
          qed by DISCH_THEN
            ((o) (X_CHOOSE_TAC `N:num`) (SPEC `p:num`)), hyp, hyp2, sufficient5;
        qed by MATCH_MP_TAC, sufficient4, fact;
      end;
    qed by X_CHOOSE_TAC `p:num` (SPEC `k:nadd` NADD_ARCH), hyp, sufficient3;
  qed by REWRITE_TAC [NOT_FORALL_THM], sufficient2;
qed by CONV_TAC CONTRAPOS_CONV, sufficient;
|miz}));;

let NADD_ARCH_LEMMA = Miz3_inline.prove
 (`!x y z. (!n. &n ** x <<= &n ** y ++ z) ==> x <<= y`,
  ("@binding:realax.ml:803:4:NADD_ARCH_LEMMA:0", {miz|forall x y z.
    (forall n.
         nadd_le (nadd_mul (nadd_of_num n) x)
         (nadd_add (nadd_mul (nadd_of_num n) y) z))
    ==> nadd_le x y
proof
  let x y z be nadd;
  assume forall n.
      nadd_le (nadd_mul (nadd_of_num n) x)
      (nadd_add (nadd_mul (nadd_of_num n) y) z) [hyp];
  now [first]
    assume nadd_le x y [hyp2];
    thus nadd_le x y by ASM_REWRITE_TAC [], hyp2;
  end;
  now [second]
    assume nadd_le y x [hyp3];
    thus nadd_le x y
    proof
      now [sufficient]
        let d be nadd;
        assume nadd_eq x (nadd_add y d) [hyp4];
        thus nadd_le x y
        proof
          nadd_eq x y [sufficient2]
          proof
            exists y'. nadd_eq x y' /\ nadd_eq y' y [sufficient3]
            proof
              take nadd_add y d;
              nadd_eq (nadd_add y d) y [sufficient4]
              proof
                exists y'. nadd_eq (nadd_add y d) y' /\ nadd_eq y' y [sufficient5]
                proof
                  take nadd_add y (nadd_of_num 0);
                  thus nadd_eq (nadd_add y d) (nadd_add y (nadd_of_num 0))
                  proof
                    nadd_eq y y /\ nadd_eq d (nadd_of_num 0) [sufficient6]
                    proof
                      nadd_eq d (nadd_of_num 0) [sufficient7]
                      proof
                        exists k. forall n. nadd_le (nadd_mul (nadd_of_num n) d) k [sufficient8]
                        proof
                          take z;
                        qed by ASM_MESON_TAC
                          [NADD_MUL_WELLDEF;
                          NADD_LE_WELLDEF;
                          NADD_LDISTRIB;
                          NADD_LE_LADD;
                          NADD_EQ_REFL], hyp, hyp3, hyp4;
                      qed by MATCH_MP_TAC NADD_ARCH_ZERO, sufficient8;
                    qed by REWRITE_TAC [NADD_EQ_REFL], sufficient7;
                  qed by MATCH_MP_TAC NADD_ADD_WELLDEF, sufficient6;
                  thus nadd_eq (nadd_add y (nadd_of_num 0)) y by ASM_MESON_TAC [NADD_ADD_LID; NADD_ADD_WELLDEF; NADD_EQ_TRANS; NADD_ADD_SYM], hyp, hyp3, hyp4;
                end;
              qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient5;
            qed by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, sufficient4;
          qed by MATCH_MP_TAC NADD_EQ_TRANS, sufficient3;
        qed by MATCH_MP_TAC NADD_EQ_IMP_LE, sufficient2;
      end;
    qed by FIRST_ASSUM
      ((o) (X_CHOOSE_TAC `d:nadd`) (MATCH_MP NADD_LE_EXISTS)), hyp, hyp3, sufficient;
  end;
qed by DISJ_CASES_TAC
  (SPECL [`x:nadd`; `y:nadd`] NADD_LE_TOTAL), hyp, first, second;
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
        (!(n:num).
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
                      ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd))) [33]
        proof
          assume !(n:num).
                     ?(x:nadd).
                         (P:nadd->bool) (x:nadd) /\
                         (nadd_le:nadd->nadd->bool)
                         ((nadd_of_num:num->nadd)
                         ((r:num->num) (n:num)))
                         ((nadd_mul:nadd->nadd->nadd)
                          ((nadd_of_num:num->nadd) (n:num))
                         (x:nadd)) [34];
          !(i:num) (n:num).
              (i:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (i:num) + (n:num) [35]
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
                    (n:num) * (r:num->num) (i:num) + (n:num) [36]
            proof
              let x be nadd;
              assume (nadd_le:nadd->nadd->bool)
                     ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     (x:nadd)) [37];
              assume (P:nadd->bool) (x:nadd) [38];
              (nadd_eq:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_of_num:num->nadd) ((r:num->num) (n:num))))
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num))) [39]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC NADD_OF_NUM_MUL),4,3,32,34,38,37;
              (nadd_eq:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NADD_EQ_SYM]),4,3,32,34,38,37,39;
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,34,38,37,40;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_of_num:num->nadd) ((r:num->num) (n:num))))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,34,38,37,37;
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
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
              (x:nadd))) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,38,37,41,42;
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
                  (x:nadd))) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_of_num:num->nadd) ((r:num->num) (n:num)))")),4,3,32,34,38,37,43;
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd))) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,38,37,44;
              (nadd_eq:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_of_num:num->nadd) (n:num)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd) (i:num))) /\
              (nadd_eq:nadd->nadd->bool) (x:nadd) (x:nadd) [46]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [NADD_MUL_SYM; NADD_EQ_REFL]),4,3,32,34,38,37;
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
              (x:nadd)) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_MUL_WELLDEF),4,3,32,34,38,37,46;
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
              (x:nadd))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [NADD_EQ_SYM] NADD_MUL_ASSOC]),4,3,32,34,38,37,47;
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
                  (x:nadd))) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_of_num:num->nadd) (i:num)))\n(x:nadd)")),4,3,32,34,38,37,48;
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
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),4,3,32,34,38,37,49;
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
              (x:nadd))) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NADD_MUL_ASSOC]),4,3,32,34,38,37,50;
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
                  (x:nadd))) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd)\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_of_num:num->nadd) (n:num)))\n(x:nadd)")),4,3,32,34,38,37,51;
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
              (x:nadd))) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_TRANS),4,3,32,34,38,37,52;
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
              (x:nadd))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,34,38,37,53;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              (x:nadd))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num)))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,34,38,37,38;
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
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,34,38,37,55;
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
              ((SUC:num->num) ((r:num->num) (i:num))))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,38,37,54,56;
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
                  ((SUC:num->num) ((r:num->num) (i:num))))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num)) (x:nadd))")),4,3,32,34,38,37,57;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd)))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num))))) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,38,37,58;
              (nadd_eq:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num)))))
              ((nadd_of_num:num->nadd)
              ((n:num) * (SUC:num->num) ((r:num->num) (i:num)))) [60]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [NADD_OF_NUM_MUL]),4,3,32,34,38,37;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num)))))
              ((nadd_of_num:num->nadd)
              ((n:num) * (SUC:num->num) ((r:num->num) (i:num)))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_EQ_IMP_LE),4,3,32,34,38,37,60;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num)))))
              ((nadd_of_num:num->nadd)
              ((n:num) + (n:num) * (r:num->num) (i:num))) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MULT_SUC]),4,3,32,34,38,37,61;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              ((nadd_of_num:num->nadd)
              ((SUC:num->num) ((r:num->num) (i:num)))))
              ((nadd_of_num:num->nadd)
              ((n:num) * (r:num->num) (i:num) + (n:num))) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,34,38,37,62;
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
              ((n:num) * (r:num->num) (i:num) + (n:num))) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,38,37,59,63;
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
                  ((n:num) * (r:num->num) (i:num) + (n:num))) [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num))\n((nadd_of_num:num->nadd) ((SUC:num->num) ((r:num->num) (i:num))))")),4,3,32,34,38,37,64;
              (nadd_le:nadd->nadd->bool)
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (i:num))
              ((nadd_mul:nadd->nadd->nadd)
               ((nadd_of_num:num->nadd) (n:num))
              (x:nadd)))
              ((nadd_of_num:num->nadd)
              ((n:num) * (r:num->num) (i:num) + (n:num))) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,38,37,65;
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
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
              ((n:num) * (r:num->num) (i:num) + (n:num))) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,38,37,45,66;
              ?(y:nadd).
                  (nadd_le:nadd->nadd->bool)
                  ((nadd_of_num:num->nadd)
                  ((i:num) * (r:num->num) (n:num)))
                  (y:nadd) /\
                  (nadd_le:nadd->nadd->bool) (y:nadd)
                  ((nadd_of_num:num->nadd)
                  ((n:num) * (r:num->num) (i:num) + (n:num))) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (i:num))\n((nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (x:nadd))")),4,3,32,34,38,37,67;
              (nadd_le:nadd->nadd->bool)
              ((nadd_of_num:num->nadd)
              ((i:num) * (r:num->num) (n:num)))
              ((nadd_of_num:num->nadd)
              ((n:num) * (r:num->num) (i:num) + (n:num))) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,38,37,68;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NADD_OF_NUM_LE]),4,3,32,34,38,37,69;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "x:nadd") STRIP_ASSUME_TAC)
     (SPEC (parse_term "n:num")))),4,3,32,34,36;
          !(n:num) (i:num).
              (i:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (i:num) + (n:num) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,32,34,35;
          (!(n:num) (i:num).
               (i:num) * (r:num->num) (n:num) <=
               (n:num) * (r:num->num) (i:num) + (n:num))
          ==> (?(M:nadd).
                   (!(x:nadd).
                        (P:nadd->bool) (x:nadd)
                        ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                            (M:nadd)) /\
                   (!(M':nadd).
                        (!(x:nadd).
                             (P:nadd->bool) (x:nadd)
                             ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                                 (M':nadd))
                        ==> (nadd_le:nadd->nadd->bool) (M:nadd)
                            (M':nadd))) [71]
          proof
            assume !(n:num) (i:num).
                       (i:num) * (r:num->num) (n:num) <=
                       (n:num) * (r:num->num) (i:num) + (n:num) [72];
            !(n:num) (i:num).
                (i:num) * (r:num->num) (n:num) <=
                (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [73]
            proof
              let n i be num;
              (i:num) * (r:num->num) (n:num) <=
              (n:num) * (r:num->num) (i:num) + (n:num) /\
              (n:num) * (r:num->num) (i:num) + (n:num) <=
              (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [74]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_ASSOC; LE_ADD]),4,3,32,34,72;
              ?(n':num).
                  (i:num) * (r:num->num) (n:num) <= (n':num) /\
                  (n':num) <=
                  (n:num) * (r:num->num) (i:num) + (n:num) + (i:num) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n * r(i:num) + n")),4,3,32,34,72,74;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,32,34,72,75;
            !(m:num) (n:num).
                (m:num) * (r:num->num) (n:num) <=
                (n:num) * (r:num->num) (m:num) + (n:num) + (m:num) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "n:num"]),4,3,32,34,72,73;
            (!(m:num) (n:num).
                 (m:num) * (r:num->num) (n:num) <=
                 (n:num) * (r:num->num) (m:num) + (n:num) + (m:num)) /\
            (!(n:num) (m:num).
                 (n:num) * (r:num->num) (m:num) <=
                 (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,32,34,72,76;
            (!(m:num) (n:num).
                 (m:num) * (r:num->num) (n:num) <=
                 (n:num) * (r:num->num) (m:num) + (m:num) + (n:num)) /\
            (!(n:num) (m:num).
                 (n:num) * (r:num->num) (m:num) <=
                 (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC
  ((o) ((o) LAND_CONV (funpow 2 BINDER_CONV)) (funpow 2 RAND_CONV)) [ADD_SYM]),4,3,32,34,72,77;
            (!(m:num) (n:num).
                 (m:num) * (r:num->num) (n:num) <=
                 (n:num) * (r:num->num) (m:num) + (m:num) + (n:num)) /\
            (!(m:num) (n:num).
                 (n:num) * (r:num->num) (m:num) <=
                 (m:num) * (r:num->num) (n:num) + (m:num) + (n:num)) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [SWAP_FORALL_THM]),4,3,32,34,72,78;
            !(m:num) (n:num).
                (m:num) * (r:num->num) (n:num) <=
                (n:num) * (r:num->num) (m:num) + (m:num) + (n:num) /\
                (n:num) * (r:num->num) (m:num) <=
                (m:num) * (r:num->num) (n:num) + (m:num) + (n:num) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,3,32,34,72,79;
            !(m:num) (n:num).
                (m:num) * (r:num->num) (n:num) <=
                (n:num) * (r:num->num) (m:num) +
                1 * ((m:num) + (n:num)) /\
                (n:num) * (r:num->num) (m:num) <=
                (m:num) * (r:num->num) (n:num) +
                1 * ((m:num) + (n:num)) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),4,3,32,34,72,80;
            ?(B:num).
                !(m:num) (n:num).
                    (m:num) * (r:num->num) (n:num) <=
                    (n:num) * (r:num->num) (m:num) +
                    (B:num) * ((m:num) + (n:num)) /\
                    (n:num) * (r:num->num) (m:num) <=
                    (m:num) * (r:num->num) (n:num) +
                    (B:num) * ((m:num) + (n:num)) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,32,34,72,81;
            (is_nadd:(num->num)->bool) (r:num->num) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [is_nadd; DIST_LE_CASES]),4,3,32,34,72,82;
            (dest_nadd:nadd->num->num)
            ((mk_nadd:(num->num)->nadd) (r:num->num)) =
            (r:num->num) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM nadd_rep]),4,3,32,34,72,83;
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
                         (M':nadd)) [85]
            proof
              assume (dest_nadd:nadd->num->num)
                     ((mk_nadd:(num->num)->nadd) (r:num->num)) =
                     (r:num->num) [86];
              !(x:nadd).
                  (P:nadd->bool) (x:nadd)
                  ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                      ((mk_nadd:(num->num)->nadd) (r:num->num)) [87]
              proof
                let x be nadd;
                (P:nadd->bool) (x:nadd)
                ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                    ((mk_nadd:(num->num)->nadd) (r:num->num)) [88]
                proof
                  assume (P:nadd->bool) (x:nadd) [89];
                  !(n:num).
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (x:nadd))
                      ((nadd_add:nadd->nadd->nadd)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       ((mk_nadd:(num->num)->nadd) (r:num->num)))
                      ((nadd_of_num:num->nadd) 2)) [90]
                  proof
                    let n be num;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (x:nadd))
                    ((nadd_of_num:num->nadd)
                    ((SUC:num->num) ((r:num->num) (n:num)))) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,34,72,86,89,89;
                    !(i:num).
                        (n:num) <= (i:num)
                        ==> (r:num->num) (n:num) * (i:num) <=
                            ((n:num) * (r:num->num) (i:num) + (i:num)) +
                            0 [92]
                    proof
                      let i be num;
                      (n:num) <= (i:num)
                      ==> (r:num->num) (n:num) * (i:num) <=
                          ((n:num) * (r:num->num) (i:num) + (i:num)) +
                          0 [93]
                      proof
                        assume (n:num) <= (i:num) [94];
                        (i:num) * (r:num->num) (n:num) <=
                        (n:num) * (r:num->num) (i:num) + (n:num) /\
                        (n:num) * (r:num->num) (i:num) + (n:num) <=
                        ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [95]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_ADD_LCANCEL; ADD_CLAUSES]),4,3,32,34,72,86,89,94;
                        ?(n':num).
                            (i:num) * (r:num->num) (n:num) <= (n':num) /\
                            (n':num) <=
                            ((n:num) * (r:num->num) (i:num) + (i:num)) +
                            0 [96]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n * r(i:num) + n")),4,3,32,34,72,86,89,94,95;
                        (i:num) * (r:num->num) (n:num) <=
                        ((n:num) * (r:num->num) (i:num) + (i:num)) + 0 [97]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,32,34,72,86,89,94,96;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [MULT_SYM]),4,3,32,34,72,86,89,94,97;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,32,34,72,86,89,93;
                    !(n':num).
                        (n:num) <= (n':num)
                        ==> (r:num->num) (n:num) * (n':num) <=
                            ((n:num) * (r:num->num) (n':num) +
                             (n':num)) +
                            0 [98]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),4,3,32,34,72,86,89,92;
                    ?(B:num) (N:num).
                        !(n':num).
                            (N:num) <= (n':num)
                            ==> (r:num->num) (n:num) * (n':num) <=
                                ((n:num) * (r:num->num) (n':num) +
                                 (n':num)) +
                                (B:num) [99]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "n:num"]),4,3,32,34,72,86,89,98;
                    ?(B:num).
                        !(n':num).
                            (r:num->num) (n:num) * (n':num) <=
                            ((n:num) * (r:num->num) (n':num) +
                             (n':num)) +
                            (B:num) [100]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [BOUNDS_IGNORE]),4,3,32,34,72,86,89,99;
                    ?(B:num).
                        !(n':num).
                            (r:num->num) (n:num) * (n':num) <=
                            (B:num) +
                            (n:num) * (r:num->num) (n':num) +
                            (n':num) [101]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,34,72,86,89,100;
                    ?(B:num).
                        !(n':num).
                            (r:num->num) (n:num) * (n':num) <=
                            ((B:num) + (n:num) * (r:num->num) (n':num)) +
                            (n':num) [102]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD_ASSOC]),4,3,32,34,72,86,89,101;
                    ?(B:num).
                        !(n':num).
                            (r:num->num) (n:num) * (n':num) +
                            1 * (n':num) <=
                            (B:num) +
                            (n:num) * (r:num->num) (n':num) +
                            2 * (n':num) [103]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_2; MULT_CLAUSES; ADD_ASSOC; LE_ADD_RCANCEL]),4,3,32,34,72,86,89,102;
                    ?(B:num).
                        !(n':num).
                            (SUC:num->num) ((r:num->num) (n:num)) *
                            (n':num) <=
                            (B:num) +
                            (n:num) * (r:num->num) (n':num) +
                            2 * (n':num) [104]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; RIGHT_ADD_DISTRIB]),4,3,32,34,72,86,89,103;
                    ?(B:num).
                        !(n':num).
                            (SUC:num->num) ((r:num->num) (n:num)) *
                            (n':num) <=
                            ((n:num) * (r:num->num) (n':num) +
                             2 * (n':num)) +
                            (B:num) [105]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,32,34,72,86,89,104;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_of_num:num->nadd)
                    ((SUC:num->num) ((r:num->num) (n:num))))
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     ((mk_nadd:(num->num)->nadd) (r:num->num)))
                    ((nadd_of_num:num->nadd) 2)) [106]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [nadd_le; NADD_ADD; NADD_MUL; NADD_OF_NUM]),4,3,32,34,72,86,89,105;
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
                    ((nadd_of_num:num->nadd) 2)) [107]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,72,86,89,91,106;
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
                        ((nadd_of_num:num->nadd) 2)) [108]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_of_num:num->nadd) ((SUC:num->num) ((r:num->num) (n:num)))")),4,3,32,34,72,86,89,107;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,72,86,89,108;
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
                          (z:nadd)) [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(nadd_of_num:num->nadd) 2")),4,3,32,34,72,86,89,90;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_ARCH_LEMMA),4,3,32,34,72,86,89,109;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,32,34,72,86,88;
              !(z:nadd).
                  (!(x:nadd).
                       (P:nadd->bool) (x:nadd)
                       ==> (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd))
                  ==> (nadd_le:nadd->nadd->bool)
                      ((mk_nadd:(num->num)->nadd) (r:num->num))
                      (z:nadd) [110]
              proof
                let z be nadd;
                (!(x:nadd).
                     (P:nadd->bool) (x:nadd)
                     ==> (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd))
                ==> (nadd_le:nadd->nadd->bool)
                    ((mk_nadd:(num->num)->nadd) (r:num->num))
                    (z:nadd) [111]
                proof
                  assume !(x:nadd).
                             (P:nadd->bool) (x:nadd)
                             ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                                 (z:nadd) [112];
                  !(n:num).
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      ((mk_nadd:(num->num)->nadd) (r:num->num)))
                      ((nadd_add:nadd->nadd->nadd)
                       ((nadd_mul:nadd->nadd->nadd)
                        ((nadd_of_num:num->nadd) (n:num))
                       (z:nadd))
                      ((nadd_of_num:num->nadd) 1)) [113]
                  proof
                    let n be num;
                    !(n':num).
                        (n:num) * (r:num->num) (n':num) <=
                        (r:num->num) (n:num) * (n':num) + (n':num) [114]
                    proof
                      let n' be num;
                      (n:num) * (r:num->num) (n':num) <=
                      (n':num) * (r:num->num) (n:num) + (n':num) [115]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,32,34,72,86,112;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [MULT_SYM]),4,3,32,34,72,86,112,115;
                    !(n':num).
                        (n:num) * (r:num->num) (n':num) <=
                        ((r:num->num) (n:num) * (n':num) +
                         1 * (n':num)) +
                        0 [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4,3,32,34,72,86,112,114;
                    ?(B:num).
                        !(n':num).
                            (n:num) * (r:num->num) (n':num) <=
                            ((r:num->num) (n:num) * (n':num) +
                             1 * (n':num)) +
                            (B:num) [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,3,32,34,72,86,112,116;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    ((mk_nadd:(num->num)->nadd) (r:num->num)))
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                    ((nadd_of_num:num->nadd) 1)) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [nadd_le; NADD_ADD; NADD_MUL; NADD_OF_NUM]),4,3,32,34,72,86,112,117;
                    !(x:nadd).
                        (P:nadd->bool) (x:nadd) /\
                        (nadd_le:nadd->nadd->bool)
                        ((nadd_of_num:num->nadd)
                        ((r:num->num) (n:num)))
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (x:nadd))
                        ==> (nadd_le:nadd->nadd->bool)
                            ((nadd_of_num:num->nadd)
                            ((r:num->num) (n:num)))
                            ((nadd_mul:nadd->nadd->nadd)
                             ((nadd_of_num:num->nadd) (n:num))
                            (z:nadd)) [119]
                    proof
                      let x be nadd;
                      (nadd_le:nadd->nadd->bool)
                      ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                      ((nadd_mul:nadd->nadd->nadd)
                       ((nadd_of_num:num->nadd) (n:num))
                      (x:nadd))
                      ==> (P:nadd->bool) (x:nadd)
                      ==> (nadd_le:nadd->nadd->bool)
                          ((nadd_of_num:num->nadd)
                          ((r:num->num) (n:num)))
                          ((nadd_mul:nadd->nadd->nadd)
                           ((nadd_of_num:num->nadd) (n:num))
                          (z:nadd)) [120]
                      proof
                        assume (nadd_le:nadd->nadd->bool)
                               ((nadd_of_num:num->nadd)
                               ((r:num->num) (n:num)))
                               ((nadd_mul:nadd->nadd->nadd)
                                ((nadd_of_num:num->nadd) (n:num))
                               (x:nadd)) [121];
                        assume (P:nadd->bool) (x:nadd) [122];
                        (nadd_le:nadd->nadd->bool) (x:nadd) (z:nadd) [123]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,32,34,72,86,112,122,121,122;
                        (nadd_le:nadd->nadd->bool)
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (x:nadd))
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (z:nadd)) [124]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_LMUL),4,3,32,34,72,86,112,122,121,123;
                        (nadd_le:nadd->nadd->bool)
                        ((nadd_of_num:num->nadd)
                        ((r:num->num) (n:num)))
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (x:nadd)) /\
                        (nadd_le:nadd->nadd->bool)
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (x:nadd))
                        ((nadd_mul:nadd->nadd->nadd)
                         ((nadd_of_num:num->nadd) (n:num))
                        (z:nadd)) [125]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,32,34,72,86,112,122,121,124;
                        ?(y:nadd).
                            (nadd_le:nadd->nadd->bool)
                            ((nadd_of_num:num->nadd)
                            ((r:num->num) (n:num)))
                            (y:nadd) /\
                            (nadd_le:nadd->nadd->bool) (y:nadd)
                            ((nadd_mul:nadd->nadd->nadd)
                             ((nadd_of_num:num->nadd) (n:num))
                            (z:nadd)) [126]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_mul:nadd->nadd->nadd) ((nadd_of_num:num->nadd) (n:num)) (x:nadd)")),4,3,32,34,72,86,112,122,121,125;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,72,86,112,122,121,126;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN STRIP_ASSUME_TAC),4,3,32,34,72,86,112,120;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                    ((nadd_mul:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) (n:num))
                    (z:nadd)) [127] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "x:nadd") MP_TAC)
     (SPEC (parse_term "n:num")))),4,3,32,34,72,86,112,119;
                    (nadd_le:nadd->nadd->bool)
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))
                    ((nadd_of_num:num->nadd) 1))
                    ((nadd_add:nadd->nadd->nadd)
                     ((nadd_mul:nadd->nadd->nadd)
                      ((nadd_of_num:num->nadd) (n:num))
                     (z:nadd))
                    ((nadd_of_num:num->nadd) 1)) [128]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NADD_LE_RADD]),4,3,32,34,72,86,112,127;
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
                    ((nadd_of_num:num->nadd) 1)) [129]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,72,86,112,118,128;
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
                        ((nadd_of_num:num->nadd) 1)) [130]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(nadd_add:nadd->nadd->nadd) ((nadd_of_num:num->nadd) ((r:num->num) (n:num)))\n((nadd_of_num:num->nadd) 1)")),4,3,32,34,72,86,112,129;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_LE_TRANS),4,3,32,34,72,86,112,130;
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
                          (z':nadd)) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(nadd_of_num:num->nadd) 1")),4,3,32,34,72,86,112,113;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NADD_ARCH_LEMMA),4,3,32,34,72,86,112,131;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,32,34,72,86,111;
              !(M':nadd).
                  (!(x:nadd).
                       (P:nadd->bool) (x:nadd)
                       ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                           (M':nadd))
                  ==> (nadd_le:nadd->nadd->bool)
                      ((mk_nadd:(num->num)->nadd) (r:num->num))
                      (M':nadd) [132]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:nadd")),4,3,32,34,72,86,110;
              (!(x:nadd).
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
                       (M':nadd)) [133]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,32,34,72,86,87,132;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,32,34,72,86,133;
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
                     (M':nadd)) [134] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(dest_nadd:nadd->num->num) ((mk_nadd:(num->num)->nadd) (r:num->num)) =\n(r:num->num)")
  ASSUME_TAC),4,3,32,34,72,84,85;
            ?(M:nadd).
                (!(x:nadd).
                     (P:nadd->bool) (x:nadd)
                     ==> (nadd_le:nadd->nadd->bool) (x:nadd) (M:nadd)) /\
                (!(M':nadd).
                     (!(x:nadd).
                          (P:nadd->bool) (x:nadd)
                          ==> (nadd_le:nadd->nadd->bool) (x:nadd)
                              (M':nadd))
                     ==> (nadd_le:nadd->nadd->bool) (M:nadd) (M':nadd)) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(mk_nadd:(num->num)->nadd) (r:num->num)")),4,3,32,34,72,134;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,32,34,72,135;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n i. i * r(n) <= n * r(i) + n") ASSUME_TAC),4,3,32,34,70,71;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,3,32,33;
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
  ("@binding:realax.ml:933:4:NADD_UBOUND:0", {miz|forall x. exists B N. forall n. N <= n ==> dest_nadd x n <= B * n
proof
  let x be nadd;
  now [sufficient]
    let A1 A2 be num;
    assume forall n. dest_nadd x n <= A1 * n + A2 [hyp];
    thus exists B N. forall n. N <= n ==> dest_nadd x n <= B * n
    proof
      take A1 + A2;
      take 1;
      let n be num;
      assume 1 <= n [hyp2];
      exists n'. dest_nadd x n <= n' /\ n' <= (A1 + A2) * n [sufficient2]
      proof
        take A1 * n + A2;
        A2 <= A2 * n [sufficient4] by (GEN_REWRITE_TAC LAND_CONV [GSYM (el 3 (CONJUNCTS MULT_CLAUSES))] THEN ASM_REWRITE_TAC [LE_MULT_LCANCEL]), hyp, hyp2;
        A1 * n + A2 <= (A1 + A2) * n [sufficient3] by REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL], sufficient4;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC LE_TRANS, sufficient2;
  end;
qed by X_CHOOSE_THEN `A1:num` (X_CHOOSE_TAC `A2:num`)
  (SPEC `x:nadd` NADD_BOUND), sufficient;
|miz}));;

let NADD_NONZERO = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !n. N <= n ==> ~(fn x n = 0)`,
  ("@binding:realax.ml:944:4:NADD_NONZERO:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists N. forall n. N <= n ==> ~(dest_nadd x n = 0)))
proof
  let x be nadd;
  (forall k.
       exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x))
  ==> (exists N. forall n. N <= n ==> ~(dest_nadd x n = 0)) [sufficient]
  proof
    (exists N. nadd_le (nadd_of_num 1) (nadd_mul (nadd_of_num N) x))
    ==> (exists N. forall n. N <= n ==> ~(dest_nadd x n = 0)) [sufficient2]
    proof
      (exists N B. forall n. n <= N * dest_nadd x n + B)
      ==> (exists N. forall n. N <= n ==> ~(dest_nadd x n = 0)) [sufficient3]
      proof
        assume exists N B. forall n. n <= N * dest_nadd x n + B [given];
        consider A1 A2 such that forall n. n <= A1 * dest_nadd x n + A2 [given_fact] by MESON_TAC, given;
        take A2 + 1;
        let n be num;
        now [sufficient4]
          assume A2 + 1 <= n [hyp];
          assume dest_nadd x n = 0 [hyp2];
          thus false
          proof
            exists n. (A1 * dest_nadd x n + A2) + 1 <= n [sufficient6] by (EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]), hyp, hyp2;
            (forall n. n <= A1 * dest_nadd x n + A2) ==> false [sufficient5] by REWRITE_TAC [NOT_FORALL_THM; NOT_LE; GSYM LE_SUC_LT; ADD1], sufficient6;
          qed by MATCH_MP_TAC, sufficient5, given_fact;
        end;
      qed by REPEAT DISCH_TAC, given_fact, sufficient4;
    qed by REWRITE_TAC [nadd_le; NADD_MUL; NADD_OF_NUM; MULT_CLAUSES], sufficient3;
  qed by DISCH_THEN ((o) MP_TAC (SPEC `1`)), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_ARCH_MULT)), sufficient;
|miz}));;

let NADD_LBOUND = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?A N. !n. N <= n ==> n <= A * fn x n`,
  ("@binding:realax.ml:955:4:NADD_LBOUND:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n))
proof
  let x be nadd;
  assume ~nadd_eq x (nadd_of_num 0) [hyp];
  now [sufficient]
    let N be num;
    assume forall n. N <= n ==> ~(dest_nadd x n = 0) [hyp2];
    thus exists A N. forall n. N <= n ==> n <= A * dest_nadd x n
    proof
      forall k.
          exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x) [fact] by MATCH_MP NADD_ARCH_MULT, hyp;
      (forall k.
           exists N. nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N) x))
      ==> (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n) [sufficient2]
      proof
        (exists N. nadd_le (nadd_of_num 1) (nadd_mul (nadd_of_num N) x))
        ==> (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n) [sufficient3]
        proof
          (exists N B. forall n. n <= N * dest_nadd x n + B)
          ==> (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n) [sufficient4]
          proof
            assume exists N B. forall n. n <= N * dest_nadd x n + B [given];
            consider A1 A2 such that forall n. n <= A1 * dest_nadd x n + A2 [given_fact] by MESON_TAC, given;
            take A1 + A2;
            forall n. N <= n ==> n <= (A1 + A2) * dest_nadd x n [sufficient5]
            proof
              let n be num;
              now [sufficient6]
                assume ~(dest_nadd x n = 0) [hyp3];
                thus n <= (A1 + A2) * dest_nadd x n
                proof
                  exists n'. n <= n' /\ n' <= (A1 + A2) * dest_nadd x n [sufficient7]
                  proof
                    take A1 * dest_nadd x n + A2;
                    1 <= dest_nadd x n [sufficient11] by (REWRITE_TAC [GSYM (REWRITE_CONV [ARITH_SUC] `SUC 0`)] THEN ASM_REWRITE_TAC [GSYM NOT_LT; LT]), hyp, hyp2, given_fact, hyp3;
                    A2 = 0 \/ 1 <= dest_nadd x n [sufficient10] by DISJ2_TAC, hyp, hyp2, given_fact, hyp3, sufficient11;
                    A2 * 1 <= A2 * dest_nadd x n [sufficient9] by REWRITE_TAC [LE_MULT_LCANCEL], sufficient10;
                    A2 <= A2 * dest_nadd x n [sufficient8] by GEN_REWRITE_TAC LAND_CONV [GSYM (el 3 (CONJUNCTS MULT_CLAUSES))], hyp, hyp2, given_fact, hyp3, sufficient9;
                  qed by ASM_REWRITE_TAC [RIGHT_ADD_DISTRIB; LE_ADD_LCANCEL], hyp, hyp2, given_fact, hyp3, sufficient8;
                qed by MATCH_MP_TAC LE_TRANS, sufficient7;
              end;
            qed by DISCH_THEN (ANTE_RES_THEN ASSUME_TAC), hyp, hyp2, given_fact, sufficient6;
          qed by EXISTS_TAC `N:num`, hyp, hyp2, given_fact, sufficient5;
        qed by REWRITE_TAC [nadd_le; NADD_MUL; NADD_OF_NUM; MULT_CLAUSES], sufficient4;
      qed by DISCH_THEN ((o) MP_TAC (SPEC `1`)), hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by FIRST_ASSUM ((o) (X_CHOOSE_TAC `N:num`) (MATCH_MP NADD_NONZERO)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary function for the multiplicative inverse.                        *)
(* ------------------------------------------------------------------------- *)

let nadd_rinv = new_definition
 `nadd_rinv(x) = \n. (n * n) DIV (fn x n)`;;

let NADD_MUL_LINV_LEMMA0 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?A B. !n. nadd_rinv x n <= A * n + B`,
  ("@binding:realax.ml:979:4:NADD_MUL_LINV_LEMMA0:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists A B. forall n. nadd_rinv x n <= A * n + B))
proof
  let x be nadd;
  assume ~nadd_eq x (nadd_of_num 0) [hyp];
  exists A B N. forall n. N <= n ==> nadd_rinv x n <= A * n + B [sufficient]
  proof
    exists A N. forall n. N <= n ==> n <= A * dest_nadd x n [fact] by MATCH_MP NADD_LBOUND, hyp;
    (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n)
    ==> (exists A B N. forall n. N <= n ==> nadd_rinv x n <= A * n + B) [sufficient2]
    proof
      assume exists A N. forall n. N <= n ==> n <= A * dest_nadd x n [given];
      consider A N such that forall n. N <= n ==> n <= A * dest_nadd x n [given_fact] by MESON_TAC, given;
      forall n. SUC N <= n ==> nadd_rinv x n <= A * n + 0 [sufficient3]
      proof
        let n be num;
        assume SUC N <= n [hyp2];
        nadd_rinv x n <= A * n [sufficient4]
        proof
          (nadd_rinv x n * n <= (A * n) * n <=> nadd_rinv x n <= A * n \/ n = 0)
          ==> nadd_rinv x n <= A * n [sufficient5]
          proof
            SUC N <= n
            ==> (nadd_rinv x n * n <= (A * n) * n <=>
                 nadd_rinv x n <= A * n \/ n = 0)
            ==> nadd_rinv x n <= A * n [sufficient6]
            proof
              cases;
              suppose n = 0 [case_hyp];
              qed by ASM_REWRITE_TAC [LE; NOT_SUC], case_hyp;
              suppose ~(n = 0) [case_hyp2];
                SUC N <= n
                ==> (nadd_rinv x n * n <= (A * n) * n <=> nadd_rinv x n <= A * n)
                ==> nadd_rinv x n <= A * n [sufficient7]
                proof
                  assume SUC N <= n [hyp3];
                  nadd_rinv x n * n <= (A * n) * n [sufficient8]
                  proof
                    exists n'. nadd_rinv x n * n <= n' /\ n' <= (A * n) * n [sufficient9]
                    proof
                      take nadd_rinv x n * A * dest_nadd x n;
                      (nadd_rinv x n = 0 \/ n <= A * dest_nadd x n) /\
                      nadd_rinv x n * A * dest_nadd x n <= (A * n) * n [sufficient10]
                      proof
                        thus nadd_rinv x n = 0 \/ n <= A * dest_nadd x n
                        proof
                          n <= A * dest_nadd x n [sufficient17]
                          proof
                            N <= n [sufficient18]
                            proof
                              exists n'. N <= n' /\ n' <= n [sufficient19]
                              proof
                                take SUC N;
                              qed by ASM_REWRITE_TAC [LE; LE_REFL], hyp3;
                            qed by MATCH_MP_TAC LE_TRANS, sufficient19;
                          qed by FIRST_ASSUM MATCH_MP_TAC, hyp, given_fact, case_hyp2, hyp3, sufficient18;
                        qed by DISJ2_TAC, hyp, given_fact, case_hyp2, hyp3, sufficient17;
                        thus nadd_rinv x n * A * dest_nadd x n <= (A * n) * n
                        proof
                          (A * dest_nadd x n) * nadd_rinv x n <= (A * n) * n [sufficient11]
                          proof
                            A = 0 \/ dest_nadd x n * nadd_rinv x n <= n * n [sufficient12]
                            proof
                              dest_nadd x n * nadd_rinv x n <= n * n [sufficient13]
                              proof
                                cases;
                                suppose dest_nadd x n = 0 [case_hyp3];
                                qed by ASM_REWRITE_TAC [MULT_CLAUSES; LE_0; nadd_rinv], case_hyp3;
                                suppose ~(dest_nadd x n = 0) [case_hyp4];
                                  forall m.
                                      m = m DIV dest_nadd x n * dest_nadd x n + m MOD dest_nadd x n /\
                                      m MOD dest_nadd x n < dest_nadd x n [fact2] by MATCH_MP DIVISION, case_hyp4;
                                  dest_nadd x n * (n * n) DIV dest_nadd x n <=
                                  (n * n) DIV dest_nadd x n * dest_nadd x n + (n * n) MOD dest_nadd x n [sufficient16] by (GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC [LE_ADD]), hyp, given_fact, case_hyp2, hyp3, case_hyp4;
                                  (forall m.
                                       m = m DIV dest_nadd x n * dest_nadd x n + m MOD dest_nadd x n /\
                                       m MOD dest_nadd x n < dest_nadd x n)
                                  ==> dest_nadd x n * (n * n) DIV dest_nadd x n <= n * n [sufficient15] by DISCH_THEN (fun t -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 (SPEC_ALL t)]), hyp, given_fact, case_hyp2, hyp3, case_hyp4, sufficient16;
                                  dest_nadd x n * (n * n) DIV dest_nadd x n <= n * n [sufficient14] by MATCH_MP_TAC, sufficient15, fact2;
                                qed by ASM_REWRITE_TAC [MULT_CLAUSES; LE_0; nadd_rinv], hyp, given_fact, case_hyp2, hyp3, case_hyp4, sufficient14;
                              end;
                            qed by DISJ2_TAC, hyp, given_fact, case_hyp2, hyp3, sufficient13;
                          qed by REWRITE_TAC [GSYM MULT_ASSOC; LE_MULT_LCANCEL], sufficient12;
                        qed by GEN_REWRITE_TAC LAND_CONV [MULT_SYM], hyp, given_fact, case_hyp2, hyp3, sufficient11;
                      end;
                    qed by ASM_REWRITE_TAC [LE_MULT_LCANCEL], hyp, given_fact, case_hyp2, hyp3, sufficient10;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient9;
                qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, given_fact, case_hyp2, hyp3, sufficient8;
              qed by ASM_REWRITE_TAC [LE; NOT_SUC], hyp, given_fact, case_hyp2, sufficient7;
            end;
          qed by MATCH_MP_TAC, sufficient6, hyp2;
        qed by MP_TAC
          (SPECL [`nadd_rinv x n`; `A * n`; `n:num`]
             LE_MULT_RCANCEL), hyp, given_fact, hyp2, sufficient5;
      qed by REWRITE_TAC [ADD_CLAUSES], sufficient4;
    qed by MAP_EVERY EXISTS_TAC [`A:num`; `0`; `SUC N`], hyp, given_fact, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by ONCE_REWRITE_TAC [BOUNDS_IGNORE], sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA1 = Miz3_inline.prove
 (`!x n. ~(fn x n = 0) ==> dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  ("@binding:realax.ml:1002:4:NADD_MUL_LINV_LEMMA1:0", {miz|forall x n.
    ~(dest_nadd x n = 0)
    ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n
proof
  let x be nadd;
  let n be num;
  (forall m.
       m = m DIV dest_nadd x n * dest_nadd x n + m MOD dest_nadd x n /\
       m MOD dest_nadd x n < dest_nadd x n)
  ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [sufficient]
  proof
    now [sufficient2]
      assume (n * n) MOD dest_nadd x n < dest_nadd x n [hyp];
      thus dist
      (dest_nadd x n * nadd_rinv x n,
       (n * n) DIV dest_nadd x n * dest_nadd x n + (n * n) MOD dest_nadd x n) <=
      dest_nadd x n
      proof
        (n * n) MOD dest_nadd x n <= dest_nadd x n [sufficient5] by MATCH_MP_TAC LT_IMP_LE, hyp;
        dist
        ((n * n) DIV dest_nadd x n * dest_nadd x n,
         (n * n) DIV dest_nadd x n * dest_nadd x n + (n * n) MOD dest_nadd x n) <=
        dest_nadd x n [sufficient4] by REWRITE_TAC [DIST_RADD_0], sufficient5;
        dist
        (dest_nadd x n * (n * n) DIV dest_nadd x n,
         (n * n) DIV dest_nadd x n * dest_nadd x n + (n * n) MOD dest_nadd x n) <=
        dest_nadd x n [sufficient3] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [MULT_SYM], hyp, sufficient4;
      qed by REWRITE_TAC [nadd_rinv], sufficient3;
    end;
  qed by DISCH_THEN
    ((o) (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) (SPEC `n * n`)), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP DIVISION)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA2 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !n. N <= n ==>
         dist(fn x n * nadd_rinv(x) n, n * n) <= fn x n`,
  ("@binding:realax.ml:1011:4:NADD_MUL_LINV_LEMMA2:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists N.
         forall n.
             N <= n
             ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <=
                 dest_nadd x n))
proof
  let x be nadd;
  (exists N. forall n. N <= n ==> ~(dest_nadd x n = 0))
  ==> (exists N.
           forall n.
               N <= n
               ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <=
                   dest_nadd x n) [sufficient]
  proof
    assume exists N. forall n. N <= n ==> ~(dest_nadd x n = 0) [given];
    consider N such that forall n. N <= n ==> ~(dest_nadd x n = 0) [given_fact] by MESON_TAC, given;
    forall n.
        N <= n
        ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [sufficient2]
    proof
      let n be num;
      assume N <= n [hyp];
      ~(dest_nadd x n = 0) [sufficient3] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), given_fact, hyp;
    qed by MATCH_MP_TAC NADD_MUL_LINV_LEMMA1, sufficient3;
  qed by EXISTS_TAC `N:num`, given_fact, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_NONZERO)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA3 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !m n. N <= n ==>
        dist(m * fn x m * fn x n * nadd_rinv(x) n,
             m * fn x m * n * n) <= m * fn x m * fn x n`,
  ("@binding:realax.ml:1019:4:NADD_MUL_LINV_LEMMA3:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists N.
         forall m n.
             N <= n
             ==> dist
                 (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
                  m * dest_nadd x m * n * n) <=
                 m * dest_nadd x m * dest_nadd x n))
proof
  let x be nadd;
  (exists N.
       forall n.
           N <= n
           ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <=
               dest_nadd x n)
  ==> (exists N.
           forall m n.
               N <= n
               ==> dist
                   (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
                    m * dest_nadd x m * n * n) <=
                   m * dest_nadd x m * dest_nadd x n) [sufficient]
  proof
    assume exists N.
        forall n.
            N <= n
            ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [given];
    consider N such that forall n.
        N <= n
        ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [given_fact] by MESON_TAC, given;
    forall m n.
        N <= n
        ==> dist
            (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
             m * dest_nadd x m * n * n) <=
            m * dest_nadd x m * dest_nadd x n [sufficient2]
    proof
      let m n be num;
      assume N <= n [hyp];
      dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [sufficient5] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), given_fact, hyp;
      m * dest_nadd x m = 0 \/
      dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [sufficient4] by DISJ2_TAC, given_fact, hyp, sufficient5;
      (m * dest_nadd x m) * dist (dest_nadd x n * nadd_rinv x n,n * n) <=
      (m * dest_nadd x m) * dest_nadd x n [sufficient3] by REWRITE_TAC [LE_MULT_LCANCEL], sufficient4;
    qed by REWRITE_TAC [GSYM DIST_LMUL; MULT_ASSOC], sufficient3;
  qed by EXISTS_TAC `N:num`, given_fact, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA2)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA4 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
          (m * n) * dist(m * fn x n,n * fn x m) + (fn x m * fn x n) * (m + n)`,
  ("@binding:realax.ml:1029:4:NADD_MUL_LINV_LEMMA4:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists N.
         forall m n.
             N <= m /\ N <= n
             ==> (dest_nadd x m * dest_nadd x n) *
                 dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                 (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
                 (dest_nadd x m * dest_nadd x n) * (m + n)))
proof
  let x be nadd;
  (exists N.
       forall m n.
           N <= n
           ==> dist
               (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
                m * dest_nadd x m * n * n) <=
               m * dest_nadd x m * dest_nadd x n)
  ==> (exists N.
           forall m n.
               N <= m /\ N <= n
               ==> (dest_nadd x m * dest_nadd x n) *
                   dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                   (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
                   (dest_nadd x m * dest_nadd x n) * (m + n)) [sufficient]
  proof
    assume exists N.
        forall m n.
            N <= n
            ==> dist
                (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
                 m * dest_nadd x m * n * n) <=
                m * dest_nadd x m * dest_nadd x n [given];
    consider N such that forall m n.
        N <= n
        ==> dist
            (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
             m * dest_nadd x m * n * n) <=
            m * dest_nadd x m * dest_nadd x n [given_fact] by MESON_TAC, given;
    forall m n.
        N <= m /\ N <= n
        ==> (dest_nadd x m * dest_nadd x n) *
            dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
            (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
            (dest_nadd x m * dest_nadd x n) * (m + n) [sufficient2]
    proof
      let m n be num;
      assume N <= m /\ N <= n [hyp];
      N <= m [part] by MESON_TAC, hyp;
      N <= n [part2] by MESON_TAC, hyp;
      dist
      ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
       (dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m) <=
      dist ((m * n) * m * dest_nadd x n,(m * n) * n * dest_nadd x m) +
      (dest_nadd x m * dest_nadd x n) * m +
      (dest_nadd x m * dest_nadd x n) * n [sufficient3]
      proof
        dist
        ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
         (dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m) <=
        dist ((m * n) * n * dest_nadd x m,(m * n) * m * dest_nadd x n) +
        (dest_nadd x m * dest_nadd x n) * m +
        (dest_nadd x m * dest_nadd x n) * n [sufficient4]
        proof
          dist
          ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
           (m * n) * n * dest_nadd x m) <=
          (dest_nadd x m * dest_nadd x n) * m /\
          dist
          ((dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m,
           (m * n) * m * dest_nadd x n) <=
          (dest_nadd x m * dest_nadd x n) * n [sufficient5]
          proof
            thus dist
            ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
             (m * n) * n * dest_nadd x m) <=
            (dest_nadd x m * dest_nadd x n) * m
            proof
              dist
              (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
               m * dest_nadd x m * n * n) <=
              m * dest_nadd x m * dest_nadd x n <=>
              dist
              ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
               (m * n) * n * dest_nadd x m) <=
              (dest_nadd x m * dest_nadd x n) * m [sufficient9] by REWRITE_TAC [MULT_AC];
              dist
              (m * dest_nadd x m * dest_nadd x n * nadd_rinv x n,
               m * dest_nadd x m * n * n) <=
              m * dest_nadd x m * dest_nadd x n
              ==> dist
                  ((dest_nadd x m * dest_nadd x n) * m * nadd_rinv x n,
                   (m * n) * n * dest_nadd x m) <=
                  (dest_nadd x m * dest_nadd x n) * m [sufficient8] by MATCH_MP_TAC EQ_IMP, sufficient9;
            qed by ANTE_RES_THEN ((o) MP_TAC (SPEC `m:num`))
              (ASSUME `N <= n`), given_fact, part, part2, sufficient8;
            thus dist
            ((dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m,
             (m * n) * m * dest_nadd x n) <=
            (dest_nadd x m * dest_nadd x n) * n
            proof
              dist
              (n * dest_nadd x n * dest_nadd x m * nadd_rinv x m,
               n * dest_nadd x n * m * m) <=
              n * dest_nadd x n * dest_nadd x m <=>
              dist
              ((dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m,
               (m * n) * m * dest_nadd x n) <=
              (dest_nadd x m * dest_nadd x n) * n [sufficient7] by REWRITE_TAC [MULT_AC];
              dist
              (n * dest_nadd x n * dest_nadd x m * nadd_rinv x m,
               n * dest_nadd x n * m * m) <=
              n * dest_nadd x n * dest_nadd x m
              ==> dist
                  ((dest_nadd x m * dest_nadd x n) * n * nadd_rinv x m,
                   (m * n) * m * dest_nadd x n) <=
                  (dest_nadd x m * dest_nadd x n) * n [sufficient6] by MATCH_MP_TAC EQ_IMP, sufficient7;
            qed by ANTE_RES_THEN ((o) MP_TAC (SPEC `n:num`))
              (ASSUME `N <= m`), given_fact, part, part2, sufficient6;
          end;
        qed by MATCH_MP_TAC DIST_TRIANGLES_LE, sufficient5;
      qed by GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [DIST_SYM], given_fact, part, part2, sufficient4;
    qed by REWRITE_TAC [DIST_LMUL; LEFT_ADD_DISTRIB], sufficient3;
  qed by EXISTS_TAC `N:num`, given_fact, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA3)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA5 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (fn x m * fn x n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  ("@binding:realax.ml:1042:4:NADD_MUL_LINV_LEMMA5:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists B N.
         forall m n.
             N <= m /\ N <= n
             ==> (dest_nadd x m * dest_nadd x n) *
                 dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                 B * (m * n) * (m + n)))
proof
  let x be nadd;
  (exists N.
       forall m n.
           N <= m /\ N <= n
           ==> (dest_nadd x m * dest_nadd x n) *
               dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
               (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
               (dest_nadd x m * dest_nadd x n) * (m + n))
  ==> (exists B N.
           forall m n.
               N <= m /\ N <= n
               ==> (dest_nadd x m * dest_nadd x n) *
                   dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                   B * (m * n) * (m + n)) [sufficient]
  proof
    assume exists N.
        forall m n.
            N <= m /\ N <= n
            ==> (dest_nadd x m * dest_nadd x n) *
                dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
                (dest_nadd x m * dest_nadd x n) * (m + n) [given];
    consider N1 such that forall m n.
        N1 <= m /\ N1 <= n
        ==> (dest_nadd x m * dest_nadd x n) *
            dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
            (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
            (dest_nadd x m * dest_nadd x n) * (m + n) [given_fact] by MESON_TAC, given;
    now [sufficient2]
      let B1 be num;
      assume forall m n. dist (m * dest_nadd x n,n * dest_nadd x m) <= B1 * (m + n) [hyp];
      thus exists B N.
          forall m n.
              N <= m /\ N <= n
              ==> (dest_nadd x m * dest_nadd x n) *
                  dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                  B * (m * n) * (m + n)
      proof
        now [sufficient3]
          let N2 B2 be num;
          assume forall n. N2 <= n ==> dest_nadd x n <= B2 * n [hyp2];
          thus exists B N.
              forall m n.
                  N <= m /\ N <= n
                  ==> (dest_nadd x m * dest_nadd x n) *
                      dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                      B * (m * n) * (m + n)
          proof
            take B1 + B2 * B2;
            take N1 + N2;
            let m n be num;
            assume N1 + N2 <= m /\ N1 + N2 <= n [hyp3];
            exists n'.
                (dest_nadd x m * dest_nadd x n) *
                dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                n' /\
                n' <= (B1 + B2 * B2) * (m * n) * (m + n) [sufficient4]
            proof
              take (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
              (dest_nadd x m * dest_nadd x n) * (m + n);
              thus (dest_nadd x m * dest_nadd x n) *
              dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
              (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
              (dest_nadd x m * dest_nadd x n) * (m + n)
              proof
                N1 <= m /\ N1 <= n [sufficient17]
                proof
                  thus N1 <= m
                  proof
                    exists n. N1 <= n /\ n <= m [sufficient19]
                    proof
                      take N1 + N2;
                    qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp3;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient19;
                  thus N1 <= n
                  proof
                    exists n'. N1 <= n' /\ n' <= n [sufficient18]
                    proof
                      take N1 + N2;
                    qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp3;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient18;
                end;
              qed by FIRST_ASSUM MATCH_MP_TAC, given_fact, hyp, hyp2, hyp3, sufficient17;
              thus (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
              (dest_nadd x m * dest_nadd x n) * (m + n) <=
              (B1 + B2 * B2) * (m * n) * (m + n)
              proof
                (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) +
                (dest_nadd x m * dest_nadd x n) * (m + n) <=
                B1 * (m * n) * (m + n) + (B2 * B2) * (m * n) * (m + n) [sufficient5]
                proof
                  (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) <=
                  B1 * (m * n) * (m + n) /\
                  (dest_nadd x m * dest_nadd x n) * (m + n) <=
                  (B2 * B2) * (m * n) * (m + n) [sufficient6]
                  proof
                    thus (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) <=
                    B1 * (m * n) * (m + n)
                    proof
                      (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) <=
                      (m * n) * (m + n) * B1 [sufficient16] by (GEN_REWRITE_TAC (funpow 2 RAND_CONV) [MULT_SYM] THEN ASM_REWRITE_TAC [LE_MULT_LCANCEL]), given_fact, hyp, hyp2, hyp3;
                      (m * n) * dist (m * dest_nadd x n,n * dest_nadd x m) <=
                      ((m * n) * (m + n)) * B1 [sufficient15] by GEN_REWRITE_TAC RAND_CONV [GSYM MULT_ASSOC], given_fact, hyp, hyp2, hyp3, sufficient16;
                    qed by GEN_REWRITE_TAC RAND_CONV [MULT_SYM], given_fact, hyp, hyp2, hyp3, sufficient15;
                    thus (dest_nadd x m * dest_nadd x n) * (m + n) <=
                    (B2 * B2) * (m * n) * (m + n)
                    proof
                      (dest_nadd x m * dest_nadd x n) * (m + n) <=
                      ((B2 * m) * B2 * n) * (m + n) [sufficient7]
                      proof
                        dest_nadd x m * dest_nadd x n <= (B2 * m) * B2 * n \/ m + n = 0 [sufficient8]
                        proof
                          dest_nadd x m * dest_nadd x n <= (B2 * m) * B2 * n [sufficient9]
                          proof
                            dest_nadd x m <= B2 * m /\ dest_nadd x n <= B2 * n [sufficient10]
                            proof
                              thus dest_nadd x m <= B2 * m
                              proof
                                N2 <= m [sufficient13]
                                proof
                                  exists n. N2 <= n /\ n <= m [sufficient14]
                                  proof
                                    take N1 + N2;
                                  qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp3;
                                qed by MATCH_MP_TAC LE_TRANS, sufficient14;
                              qed by FIRST_ASSUM MATCH_MP_TAC, given_fact, hyp, hyp2, hyp3, sufficient13;
                              thus dest_nadd x n <= B2 * n
                              proof
                                N2 <= n [sufficient11]
                                proof
                                  exists n'. N2 <= n' /\ n' <= n [sufficient12]
                                  proof
                                    take N1 + N2;
                                  qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp3;
                                qed by MATCH_MP_TAC LE_TRANS, sufficient12;
                              qed by FIRST_ASSUM MATCH_MP_TAC, given_fact, hyp, hyp2, hyp3, sufficient11;
                            end;
                          qed by MATCH_MP_TAC LE_MULT2, sufficient10;
                        qed by DISJ1_TAC, given_fact, hyp, hyp2, hyp3, sufficient9;
                      qed by REWRITE_TAC [LE_MULT_RCANCEL], sufficient8;
                    qed by ONCE_REWRITE_TAC
                      [AC MULT_AC `(a * b) * (c * d) * e = ((a * c) * (b * d)) * e`], sufficient7;
                  end;
                qed by MATCH_MP_TAC LE_ADD2, sufficient6;
              qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient5;
            end;
          qed by MATCH_MP_TAC LE_TRANS, sufficient4;
        end;
      qed by X_CHOOSE_THEN `B2:num` (X_CHOOSE_TAC `N2:num`)
        (SPEC `x:nadd` NADD_UBOUND), given_fact, hyp, sufficient3;
    end;
  qed by X_CHOOSE_TAC `B1:num` (SPEC `x:nadd` NADD_CAUCHY), given_fact, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA4)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA6 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        (m * n) * dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <=
        B * (m * n) * (m + n)`,
  ("@binding:realax.ml:1073:4:NADD_MUL_LINV_LEMMA6:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists B N.
         forall m n.
             N <= m /\ N <= n
             ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                 B * (m * n) * (m + n)))
proof
  let x be nadd;
  assume ~nadd_eq x (nadd_of_num 0) [hyp];
  exists B N.
      forall m n.
          N <= m /\ N <= n
          ==> (dest_nadd x m * dest_nadd x n) *
              dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
              B * (m * n) * (m + n) [fact] by MATCH_MP NADD_MUL_LINV_LEMMA5, hyp;
  (exists B N.
       forall m n.
           N <= m /\ N <= n
           ==> (dest_nadd x m * dest_nadd x n) *
               dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
               B * (m * n) * (m + n))
  ==> (exists B N.
           forall m n.
               N <= m /\ N <= n
               ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                   B * (m * n) * (m + n)) [sufficient]
  proof
    assume exists B N.
        forall m n.
            N <= m /\ N <= n
            ==> (dest_nadd x m * dest_nadd x n) *
                dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                B * (m * n) * (m + n) [given];
    consider B1 N1 such that forall m n.
        N1 <= m /\ N1 <= n
        ==> (dest_nadd x m * dest_nadd x n) *
            dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
            B1 * (m * n) * (m + n) [given_fact] by MESON_TAC, given;
    exists A N. forall n. N <= n ==> n <= A * dest_nadd x n [fact2] by MATCH_MP NADD_LBOUND, hyp;
    (exists A N. forall n. N <= n ==> n <= A * dest_nadd x n)
    ==> (exists B N.
             forall m n.
                 N <= m /\ N <= n
                 ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                     B * (m * n) * (m + n)) [sufficient2]
    proof
      assume exists A N. forall n. N <= n ==> n <= A * dest_nadd x n [given2];
      consider B2 N2 such that forall n. N2 <= n ==> n <= B2 * dest_nadd x n [given_fact2] by MESON_TAC, given2;
      take B1 * B2 * B2;
      take N1 + N2;
      let m n be num;
      assume N1 + N2 <= m /\ N1 + N2 <= n [hyp2];
      exists n'.
          (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <= n' /\
          n' <= (B1 * B2 * B2) * (m * n) * (m + n) [sufficient3]
      proof
        take (B2 * B2) *
        (dest_nadd x m * dest_nadd x n) *
        dist (m * nadd_rinv x n,n * nadd_rinv x m);
        thus (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
        (B2 * B2) *
        (dest_nadd x m * dest_nadd x n) *
        dist (m * nadd_rinv x n,n * nadd_rinv x m)
        proof
          m * n <= ((B2 * B2) * dest_nadd x m) * dest_nadd x n \/
          dist (m * nadd_rinv x n,n * nadd_rinv x m) = 0 [sufficient10]
          proof
            m * n <= ((B2 * B2) * dest_nadd x m) * dest_nadd x n [sufficient11]
            proof
              m * n <= (B2 * dest_nadd x m) * B2 * dest_nadd x n [sufficient12]
              proof
                m <= B2 * dest_nadd x m /\ n <= B2 * dest_nadd x n [sufficient13]
                proof
                  thus m <= B2 * dest_nadd x m
                  proof
                    N2 <= m [sufficient16]
                    proof
                      exists n. N2 <= n /\ n <= m [sufficient17]
                      proof
                        take N1 + N2;
                      qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp2;
                    qed by MATCH_MP_TAC LE_TRANS, sufficient17;
                  qed by FIRST_ASSUM MATCH_MP_TAC, hyp, given_fact, given_fact2, hyp2, sufficient16;
                  thus n <= B2 * dest_nadd x n
                  proof
                    N2 <= n [sufficient14]
                    proof
                      exists n'. N2 <= n' /\ n' <= n [sufficient15]
                      proof
                        take N1 + N2;
                      qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp2;
                    qed by MATCH_MP_TAC LE_TRANS, sufficient15;
                  qed by FIRST_ASSUM MATCH_MP_TAC, hyp, given_fact, given_fact2, hyp2, sufficient14;
                end;
              qed by MATCH_MP_TAC LE_MULT2, sufficient13;
            qed by ONCE_REWRITE_TAC
              [AC MULT_AC `((a * b) * c) * d = (a * c) * (b * d)`], sufficient12;
          qed by DISJ1_TAC, hyp, given_fact, given_fact2, hyp2, sufficient11;
        qed by REWRITE_TAC [MULT_ASSOC; LE_MULT_RCANCEL], sufficient10;
        thus (B2 * B2) *
        (dest_nadd x m * dest_nadd x n) *
        dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
        (B1 * B2 * B2) * (m * n) * (m + n)
        proof
          (B2 * B2) *
          (dest_nadd x m * dest_nadd x n) *
          dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
          (B2 * B2) * B1 * (m * n) * (m + n) [sufficient4]
          proof
            B2 * B2 = 0 \/
            (dest_nadd x m * dest_nadd x n) *
            dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
            B1 * (m * n) * (m + n) [sufficient5]
            proof
              (dest_nadd x m * dest_nadd x n) *
              dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
              B1 * (m * n) * (m + n) [sufficient6]
              proof
                N1 <= m /\ N1 <= n [sufficient7]
                proof
                  thus N1 <= m
                  proof
                    exists n. N1 <= n /\ n <= m [sufficient9]
                    proof
                      take N1 + N2;
                    qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp2;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient9;
                  thus N1 <= n
                  proof
                    exists n'. N1 <= n' /\ n' <= n [sufficient8]
                    proof
                      take N1 + N2;
                    qed by ASM_REWRITE_TAC [LE_ADD; LE_ADDR], hyp2;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient8;
                end;
              qed by FIRST_ASSUM MATCH_MP_TAC, hyp, given_fact, given_fact2, hyp2, sufficient7;
            qed by DISJ2_TAC, hyp, given_fact, given_fact2, hyp2, sufficient6;
          qed by REWRITE_TAC [LE_MULT_LCANCEL], sufficient5;
        qed by ONCE_REWRITE_TAC
          [AC MULT_AC
             `(a * b * c) * (d * e) * f = (b * c) * (a * (d * e) * f)`], sufficient4;
      end;
    qed by MATCH_MP_TAC LE_TRANS, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let NADD_MUL_LINV_LEMMA7 = Miz3_inline.prove
 (`!x. ~(x === &0) ==> ?B N. !m n. N <= m /\ N <= n ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  ("@binding:realax.ml:1097:4:NADD_MUL_LINV_LEMMA7:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists B N.
         forall m n.
             N <= m /\ N <= n
             ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                 B * (m + n)))
proof
  let x be nadd;
  (exists B N.
       forall m n.
           N <= m /\ N <= n
           ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
               B * (m * n) * (m + n))
  ==> (exists B N.
           forall m n.
               N <= m /\ N <= n
               ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                   B * (m + n)) [sufficient]
  proof
    assume exists B N.
        forall m n.
            N <= m /\ N <= n
            ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                B * (m * n) * (m + n) [given];
    consider B N such that forall m n.
        N <= m /\ N <= n
        ==> (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
            B * (m * n) * (m + n) [given_fact] by MESON_TAC, given;
    forall m n.
        N + 1 <= m /\ N + 1 <= n
        ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient2]
    proof
      let m n be num;
      assume N + 1 <= m /\ N + 1 <= n [hyp];
      N <= m /\ N <= n [first]
      proof
        thus N <= m
        proof
          exists n. N <= n /\ n <= m [sufficient4]
          proof
            take N + 1;
          qed by ASM_REWRITE_TAC [LE_ADD], hyp;
        qed by MATCH_MP_TAC LE_TRANS, sufficient4;
        thus N <= n
        proof
          exists n'. N <= n' /\ n' <= n [sufficient3]
          proof
            take N + 1;
          qed by ASM_REWRITE_TAC [LE_ADD], hyp;
        qed by MATCH_MP_TAC LE_TRANS, sufficient3;
      end;
      N <= m /\ N <= n
      ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [second]
      proof
        (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
        B * (m * n) * (m + n)
        ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient5]
        proof
          (m * n) * dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
          (m * n) * B * (m + n)
          ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient6]
          proof
            m * n = 0 \/ dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n)
            ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient7]
            proof
              m * n = 0 ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient8]
              proof
                ~(dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n))
                ==> ~(m * n = 0) [sufficient9]
                proof
                  ~(m * n = 0) [sufficient10]
                  proof
                    ~(m * n <= 0) [sufficient11]
                    proof
                      SUC 0 <= m * n [sufficient12]
                      proof
                        1 * 1 <= m * n [sufficient13]
                        proof
                          1 <= m /\ 1 <= n [sufficient14]
                          proof
                            thus 1 <= m
                            proof
                              exists n. 1 <= n /\ n <= m [sufficient16]
                              proof
                                take N + 1;
                              qed by ASM_REWRITE_TAC [LE_ADDR], hyp;
                            qed by MATCH_MP_TAC LE_TRANS, sufficient16;
                            thus 1 <= n
                            proof
                              exists n'. 1 <= n' /\ n' <= n [sufficient15]
                              proof
                                take N + 1;
                              qed by ASM_REWRITE_TAC [LE_ADDR], hyp;
                            qed by MATCH_MP_TAC LE_TRANS, sufficient15;
                          end;
                        qed by MATCH_MP_TAC LE_MULT2, sufficient14;
                      qed by REWRITE_TAC [EQT_ELIM (REWRITE_CONV [ARITH] `SUC 0 = 1 * 1`)], sufficient13;
                    qed by REWRITE_TAC [NOT_LE; GSYM LE_SUC_LT], sufficient12;
                  qed by ONCE_REWRITE_TAC [GSYM (CONJUNCT1 LE)], sufficient11;
                qed by DISCH_THEN (K ALL_TAC), given_fact, hyp, sufficient10;
              qed by CONV_TAC CONTRAPOS_CONV, given_fact, hyp, sufficient9;
            qed by DISCH_THEN (DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC), given_fact, hyp, sufficient8;
          qed by REWRITE_TAC [LE_MULT_LCANCEL], sufficient7;
        qed by ONCE_REWRITE_TAC [AC MULT_AC `a * b * c = b * a * c`], sufficient6;
      qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), given_fact, hyp, sufficient5;
    qed by SUBGOAL_THEN `N <= m /\ N <= n` MP_TAC, given_fact, hyp, first, second;
  qed by MAP_EVERY EXISTS_TAC [`B:num`; `N + 1`], given_fact, sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA6)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA7a = Miz3_inline.prove
 (`!x. ~(x === &0) ==> !N. ?A B. !m n. m <= N ==>
        dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= A * n + B`,
  ("@binding:realax.ml:1119:4:NADD_MUL_LINV_LEMMA7a:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (forall N.
         exists A B.
             forall m n.
                 m <= N
                 ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                     A * n + B))
proof
  let x be nadd;
  (exists A B. forall n. nadd_rinv x n <= A * n + B)
  ==> (forall N.
           exists A B.
               forall m n.
                   m <= N
                   ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                       A * n + B) [sufficient]
  proof
    assume exists A B. forall n. nadd_rinv x n <= A * n + B [given];
    consider A0 B0 such that forall n. nadd_rinv x n <= A0 * n + B0 [given_fact] by MESON_TAC, given;
    exists A B.
        forall m n.
            m <= 0
            ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [base]
    proof
      forall m n.
          m <= 0
          ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
              nadd_rinv x 0 * n + 0 [sufficient2]
      proof
        let m n be num;
        n * nadd_rinv x 0 <= nadd_rinv x 0 * n [sufficient5] by (GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN MATCH_ACCEPT_TAC LE_REFL), given_fact;
        dist (0 * nadd_rinv x n,n * nadd_rinv x 0) <= nadd_rinv x 0 * n + 0 [sufficient4] by REWRITE_TAC [MULT_CLAUSES; DIST_LZERO; ADD_CLAUSES], sufficient5;
        m = 0
        ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= nadd_rinv x 0 * n + 0 [sufficient3] by DISCH_THEN SUBST1_TAC, given_fact, sufficient4;
      qed by REWRITE_TAC [LE], sufficient3;
    qed by MAP_EVERY EXISTS_TAC [`nadd_rinv x 0`; `0`], given_fact, sufficient2;
    now [step]
      let N be num;
      assume exists A B.
          forall m n.
              m <= N
              ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [hyp];
      thus exists A B.
          forall m n.
              m <= SUC N
              ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B
      proof
        now [sufficient6]
          let A B be num;
          assume forall m n.
              m <= N ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [hyp2];
          thus exists A B.
              forall m n.
                  m <= SUC N
                  ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B
          proof
            take A + nadd_rinv x (SUC N) + SUC N * A0;
            take SUC N * B0 + B;
            let m n be num;
            m = SUC N \/ m <= N
            ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B [sufficient7]
            proof
              dist (SUC N * nadd_rinv x n,n * nadd_rinv x (SUC N)) <=
              (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B [first]
              proof
                exists n'.
                    dist (SUC N * nadd_rinv x n,n * nadd_rinv x (SUC N)) <= n' /\
                    n' <= (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B [sufficient8]
                proof
                  take SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N);
                  SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N) <=
                  (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B [sufficient9]
                  proof
                    SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N) <=
                    (A * n + nadd_rinv x (SUC N) * n + (SUC N * A0) * n) + SUC N * B0 + B [sufficient10]
                    proof
                      SUC N * nadd_rinv x n + n * nadd_rinv x (SUC N) <=
                      ((SUC N * A0) * n + SUC N * B0) + nadd_rinv x (SUC N) * n + A * n + B [sufficient11]
                      proof
                        SUC N * nadd_rinv x n <= (SUC N * A0) * n + SUC N * B0 /\
                        n * nadd_rinv x (SUC N) <= nadd_rinv x (SUC N) * n + A * n + B [sufficient12]
                        proof
                          thus SUC N * nadd_rinv x n <= (SUC N * A0) * n + SUC N * B0 by (REWRITE_TAC [GSYM MULT_ASSOC; GSYM LEFT_ADD_DISTRIB] THEN ASM_REWRITE_TAC [LE_MULT_LCANCEL]), given_fact, hyp, hyp2;
                          thus n * nadd_rinv x (SUC N) <= nadd_rinv x (SUC N) * n + A * n + B by (GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN MATCH_ACCEPT_TAC LE_ADD), given_fact, hyp, hyp2;
                        end;
                      qed by MATCH_MP_TAC LE_ADD2, sufficient12;
                    qed by ONCE_REWRITE_TAC
                      [AC ADD_AC `(a + b + c) + d + e = (c + d) + (b + a + e)`], sufficient11;
                  qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient10;
                qed by REWRITE_TAC [DIST_ADDBOUND], sufficient9;
              qed by MATCH_MP_TAC LE_TRANS, sufficient8;
              now [second]
                assume m <= N [hyp3];
                thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B
                proof
                  exists n'.
                      dist (m * nadd_rinv x n,n * nadd_rinv x m) <= n' /\
                      n' <= (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B [sufficient13]
                  proof
                    take A * n + B;
                    thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B by FIRST_ASSUM MATCH_MP_TAC, given_fact, hyp, hyp2, hyp3, hyp3;
                    thus A * n + B <=
                    (A + nadd_rinv x (SUC N) + SUC N * A0) * n + SUC N * B0 + B by (REWRITE_TAC [ADD_ASSOC; LE_ADD_RCANCEL] THEN REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]), given_fact, hyp, hyp2, hyp3;
                  end;
                qed by MATCH_MP_TAC LE_TRANS, sufficient13;
              end;
            qed by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC), given_fact, hyp, hyp2, first, second;
          qed by REWRITE_TAC [LE], sufficient7;
        end;
      qed by FIRST_ASSUM
        (X_CHOOSE_THEN `A:num` (X_CHOOSE_TAC `B:num`)), given_fact, hyp, sufficient6;
    end;
  qed by INDUCT_TAC, base, step;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP NADD_MUL_LINV_LEMMA0)), sufficient;
|miz}));;

let NADD_MUL_LINV_LEMMA8 = Miz3_inline.prove
 (`!x. ~(x === &0) ==>
        ?B. !m n. dist(m * nadd_rinv(x) n,n * nadd_rinv(x) m) <= B * (m + n)`,
  ("@binding:realax.ml:1149:4:NADD_MUL_LINV_LEMMA8:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> (exists B.
         forall m n.
             dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n)))
proof
  let x be nadd;
  assume ~nadd_eq x (nadd_of_num 0) [hyp];
  exists B N.
      forall m n.
          N <= m /\ N <= n
          ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [fact] by MATCH_MP NADD_MUL_LINV_LEMMA7, hyp;
  (exists B N.
       forall m n.
           N <= m /\ N <= n
           ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n))
  ==> (exists B.
           forall m n.
               dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n)) [sufficient]
  proof
    assume exists B N.
        forall m n.
            N <= m /\ N <= n
            ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [given];
    consider B0 N such that forall m n.
        N <= m /\ N <= n
        ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B0 * (m + n) [given_fact] by MESON_TAC, given;
    (exists A B.
         forall m n.
             m <= N
             ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B)
    ==> (exists B.
             forall m n.
                 dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n)) [sufficient2]
    proof
      assume exists A B.
          forall m n.
              m <= N
              ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [given2];
      consider A B such that forall m n.
          m <= N ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [given_fact2] by MESON_TAC, given2;
      exists A B.
          dist (0 * nadd_rinv x 0,0 * nadd_rinv x 0) = 0 /\
          (forall m n.
               dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * (m + n) + B) [sufficient3]
      proof
        exists A B.
            forall m n.
                dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * (m + n) + B [sufficient4]
        proof
          take A + B0;
          forall m n.
              dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
              (A + B0) * (m + n) + B [sufficient5]
          proof
            let m n be num;
            now [first]
              assume N <= m [hyp2];
              thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= (A + B0) * (m + n) + B
              proof
                now [first2]
                  assume N <= n [hyp3];
                  thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= (A + B0) * (m + n) + B
                  proof
                    exists n'.
                        dist (m * nadd_rinv x n,n * nadd_rinv x m) <= n' /\
                        n' <= (A + B0) * (m + n) + B [sufficient6]
                    proof
                      take B0 * (m + n);
                      thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B0 * (m + n) by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, given_fact, given_fact2, hyp2, hyp3;
                      thus B0 * (m + n) <= (A + B0) * (m + n) + B by (GEN_REWRITE_TAC ((o) RAND_CONV (funpow 2 LAND_CONV)) [ADD_SYM] THEN REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]), hyp, given_fact, given_fact2, hyp2, hyp3;
                    end;
                  qed by MATCH_MP_TAC LE_TRANS, sufficient6;
                end;
                n <= N
                ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                    (A + B0) * (m + n) + B [second]
                proof
                  now [sufficient7]
                    assume forall n'. dist (n * nadd_rinv x n',n' * nadd_rinv x n) <= A * n' + B [hyp4];
                    thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= (A + B0) * (m + n) + B
                    proof
                      exists n'.
                          dist (m * nadd_rinv x n,n * nadd_rinv x m) <= n' /\
                          n' <= (A + B0) * (m + n) + B [sufficient8]
                      proof
                        take A * m + B;
                        dist (n * nadd_rinv x m,m * nadd_rinv x n) <= A * m + B /\
                        A * m + B <= (A + B0) * (m + n) + B [sufficient9] by (ASM_REWRITE_TAC [LE_ADD_RCANCEL] THEN REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]), hyp, given_fact, given_fact2, hyp2, hyp4;
                      qed by ONCE_REWRITE_TAC [DIST_SYM], sufficient9;
                    qed by MATCH_MP_TAC LE_TRANS, sufficient8;
                  end;
                qed by DISCH_THEN (ANTE_RES_THEN ASSUME_TAC), hyp, given_fact, given_fact2, hyp2, sufficient7;
              qed by DISJ_CASES_THEN2 ASSUME_TAC MP_TAC
                (SPECL [`N:num`; `n:num`] LE_CASES), hyp, given_fact, given_fact2, hyp2, first2, second;
            end;
            m <= N
            ==> dist (m * nadd_rinv x n,n * nadd_rinv x m) <=
                (A + B0) * (m + n) + B [second2]
            proof
              now [sufficient10]
                assume forall n. dist (m * nadd_rinv x n,n * nadd_rinv x m) <= A * n + B [hyp5];
                thus dist (m * nadd_rinv x n,n * nadd_rinv x m) <= (A + B0) * (m + n) + B
                proof
                  exists n'.
                      dist (m * nadd_rinv x n,n * nadd_rinv x m) <= n' /\
                      n' <= (A + B0) * (m + n) + B [sufficient11]
                  proof
                    take A * n + B;
                    A * n <= (A + B0) * (m + n) [sufficient12] by (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [ADD_SYM] THEN REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; LE_ADD]), hyp, given_fact, given_fact2, hyp5;
                  qed by ASM_REWRITE_TAC [LE_ADD_RCANCEL], hyp, given_fact, given_fact2, hyp5, sufficient12;
                qed by MATCH_MP_TAC LE_TRANS, sufficient11;
              end;
            qed by DISCH_THEN (ANTE_RES_THEN ASSUME_TAC), hyp, given_fact, given_fact2, sufficient10;
          qed by DISJ_CASES_THEN2 ASSUME_TAC MP_TAC
            (SPECL [`N:num`; `m:num`] LE_CASES), hyp, given_fact, given_fact2, first, second2;
        qed by EXISTS_TAC `B:num`, hyp, given_fact, given_fact2, sufficient5;
      qed by REWRITE_TAC [DIST_REFL], sufficient4;
    qed by MATCH_MP_TAC BOUNDS_NOTZERO, sufficient3;
  qed by FIRST_ASSUM
    ((o) ((o) MP_TAC (SPEC `N:num`))
       (MATCH_MP NADD_MUL_LINV_LEMMA7a)), hyp, given_fact, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the multiplicative inverse proper.                                    *)
(* ------------------------------------------------------------------------- *)

let nadd_inv = new_definition
  `nadd_inv(x) = if x === &0 then &0 else afn(nadd_rinv x)`;;

override_interface ("inv",`nadd_inv:nadd->nadd`);;

let NADD_INV = Miz3_inline.prove
 (`!x. fn(nadd_inv x) = if x === &0 then (\n. 0) else nadd_rinv x`,
  ("@binding:realax.ml:1188:4:NADD_INV:0", {miz|!x. (dest_nadd (nadd_inv x) =
(if nadd_eq x (nadd_of_num 0) then \n. 0 else nadd_rinv x))
proof
  let x be nadd;
  dest_nadd
  (if nadd_eq x (nadd_of_num 0)
   then nadd_of_num 0
   else mk_nadd (nadd_rinv x)) =
  (if nadd_eq x (nadd_of_num 0) then \n. 0 else nadd_rinv x) [sufficient]
  proof
    cases;
    suppose nadd_eq x (nadd_of_num 0) [case_hyp];
    qed by ASM_REWRITE_TAC [NADD_OF_NUM; MULT_CLAUSES], case_hyp;
    suppose ~nadd_eq x (nadd_of_num 0) [case_hyp2];
      exists B.
          forall m n.
              dist (m * nadd_rinv x n,n * nadd_rinv x m) <= B * (m + n) [sufficient3] by MATCH_MP_TAC NADD_MUL_LINV_LEMMA8, case_hyp2;
      dest_nadd (mk_nadd (nadd_rinv x)) = nadd_rinv x [sufficient2] by REWRITE_TAC [GSYM nadd_rep; is_nadd], sufficient3;
    qed by ASM_REWRITE_TAC [NADD_OF_NUM; MULT_CLAUSES], case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [nadd_inv], sufficient;
|miz}));;

let NADD_MUL_LINV = Miz3_inline.prove
 (`!x. ~(x === &0) ==> inv(x) ** x === &1`,
  ("@binding:realax.ml:1195:4:NADD_MUL_LINV:0", {miz|!x. (~nadd_eq x (nadd_of_num 0)
==> nadd_eq (nadd_mul (nadd_inv x) x) (nadd_of_num 1))
proof
  let x be nadd;
  assume ~nadd_eq x (nadd_of_num 0) [hyp];
  exists B.
      forall n.
          dist
          (dest_nadd (nadd_inv x) (dest_nadd x n),
           dest_nadd (nadd_of_num 1) n) <=
          B [sufficient]
  proof
    exists A B.
        forall n.
            n *
            dist
            (dest_nadd (nadd_inv x) (dest_nadd x n),
             dest_nadd (nadd_of_num 1) n) <=
            A * n + B [sufficient2]
    proof
      now [sufficient3]
        let A1 B1 be num;
        assume forall n.
            dist
            (n * dest_nadd (nadd_inv x) (dest_nadd x n),
             dest_nadd (nadd_inv x) n * dest_nadd x n) <=
            A1 * n + B1 [hyp2];
        thus exists A B.
            forall n.
                n *
                dist
                (dest_nadd (nadd_inv x) (dest_nadd x n),
                 dest_nadd (nadd_of_num 1) n) <=
                A * n + B
        proof
          exists A B.
              forall n.
                  dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n * n) <=
                  A * n + B [sufficient4]
          proof
            now [sufficient5]
              let N be num;
              assume forall n.
                  N <= n
                  ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [hyp3];
              thus exists A B.
                  forall n.
                      dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n * n) <=
                      A * n + B
              proof
                now [sufficient6]
                  let A' B' be num;
                  assume forall n. dest_nadd x n <= A' * n + B' [hyp4];
                  thus exists A B.
                      forall n.
                          dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n * n) <=
                          A * n + B
                  proof
                    exists A2 B2.
                        forall n. dist (dest_nadd x n * nadd_rinv x n,n * n) <= A2 * n + B2 [first]
                    proof
                      take A';
                      exists B2 N.
                          forall n.
                              N <= n
                              ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= A' * n + B2 [sufficient7]
                      proof
                        forall n.
                            N <= n
                            ==> dist (dest_nadd x n * nadd_rinv x n,n * n) <= A' * n + B' [sufficient8]
                        proof
                          let n be num;
                          assume N <= n [hyp5];
                          exists n'.
                              dist (dest_nadd x n * nadd_rinv x n,n * n) <= n' /\
                              n' <= A' * n + B' [sufficient9]
                          proof
                            take dest_nadd x n;
                            dist (dest_nadd x n * nadd_rinv x n,n * n) <= dest_nadd x n [sufficient10] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
                          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
                        qed by MATCH_MP_TAC LE_TRANS, sufficient9;
                      qed by MAP_EVERY EXISTS_TAC [`B':num`; `N:num`], hyp, hyp2, hyp3, hyp4, sufficient8;
                    qed by ONCE_REWRITE_TAC [BOUNDS_IGNORE], sufficient7;
                    now [second]
                      let A2 B2 be num;
                      assume forall n. dist (dest_nadd x n * nadd_rinv x n,n * n) <= A2 * n + B2 [hyp6];
                      thus exists A B.
                          forall n.
                              dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n * n) <=
                              A * n + B
                      proof
                        forall n.
                            dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n * n) <=
                            (A1 + A2) * n + B1 + B2 [sufficient11]
                        proof
                          let n be num;
                          exists n'.
                              dist (n * dest_nadd (nadd_inv x) (dest_nadd x n),n') +
                              dist (n',n * n) <=
                              (A1 + A2) * n + B1 + B2 [sufficient12]
                          proof
                            take dest_nadd (nadd_inv x) n * dest_nadd x n;
                            dist (dest_nadd (nadd_inv x) n * dest_nadd x n,n * n) <= A2 * n + B2 [sufficient16] by (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [MULT_SYM] THEN ASM_REWRITE_TAC [NADD_INV]), hyp, hyp2, hyp3, hyp4, hyp6;
                            dist
                            (n * dest_nadd (nadd_inv x) (dest_nadd x n),
                             dest_nadd (nadd_inv x) n * dest_nadd x n) <=
                            A1 * n + B1 /\
                            dist (dest_nadd (nadd_inv x) n * dest_nadd x n,n * n) <= A2 * n + B2 [sufficient15] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp6, sufficient16;
                            dist
                            (n * dest_nadd (nadd_inv x) (dest_nadd x n),
                             dest_nadd (nadd_inv x) n * dest_nadd x n) +
                            dist (dest_nadd (nadd_inv x) n * dest_nadd x n,n * n) <=
                            (A1 * n + B1) + A2 * n + B2 [sufficient14] by MATCH_MP_TAC LE_ADD2, sufficient15;
                            dist
                            (n * dest_nadd (nadd_inv x) (dest_nadd x n),
                             dest_nadd (nadd_inv x) n * dest_nadd x n) +
                            dist (dest_nadd (nadd_inv x) n * dest_nadd x n,n * n) <=
                            (A1 * n + A2 * n) + B1 + B2 [sufficient13] by ONCE_REWRITE_TAC
                              [AC ADD_AC `(a + b) + c + d = (a + c) + (b + d)`], sufficient14;
                          qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient13;
                        qed by MATCH_MP_TAC DIST_TRIANGLE_LE, sufficient12;
                      qed by MAP_EVERY EXISTS_TAC [`A1 + A2`; `B1 + B2`], hyp, hyp2, hyp3, hyp4, hyp6, sufficient11;
                    end;
                  qed by SUBGOAL_THEN
                    `?(A2:num) (B2:num).
                      !(n:num).
                          (dist:num#num->num)
                          ((dest_nadd:nadd->num->num) (x:nadd) (n:num) *
                           (nadd_rinv:nadd->num->num) (x:nadd) (n:num),
                           (n:num) * (n:num)) <=
                          (A2:num) * (n:num) + (B2:num)`
                    STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, first, second;
                end;
              qed by X_CHOOSE_THEN `A':num` (X_CHOOSE_TAC `B':num`)
                (SPEC `x:nadd` NADD_BOUND), hyp, hyp2, hyp3, sufficient6;
            end;
          qed by FIRST_ASSUM
            ((o) (X_CHOOSE_TAC `N:num`) (MATCH_MP NADD_MUL_LINV_LEMMA2)), hyp, hyp2, sufficient5;
        qed by REWRITE_TAC [DIST_LMUL; NADD_OF_NUM; MULT_CLAUSES], sufficient4;
      end;
    qed by X_CHOOSE_THEN `A1:num` (X_CHOOSE_TAC `B1:num`)
      (SPECL [`(nadd_inv:nadd->nadd) (x:nadd)`; `x:nadd`]
         NADD_ALTMUL), hyp, sufficient3;
  qed by ONCE_REWRITE_TAC [BOUNDS_DIVIDED], sufficient2;
qed by REWRITE_TAC [nadd_eq; NADD_MUL], sufficient;
|miz}));;

let NADD_INV_0 = Miz3_inline.prove
 (`inv(&0) === &0`,
  ("@binding:realax.ml:1220:4:NADD_INV_0:0", {miz|nadd_eq (nadd_inv (nadd_of_num 0)) (nadd_of_num 0) by REWRITE_TAC [nadd_inv; NADD_EQ_REFL];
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
  ("@binding:realax.ml:1318:4:HREAL_LE_EXISTS_DEF:0", {miz|forall m n. hreal_le m n <=> (exists d. n = hreal_add m d)
proof
  let m n be hreal;
  hreal_le m n ==> (exists d. n = hreal_add m d) [forward] by REWRITE_TAC [HREAL_LE_EXISTS];
  (exists d. n = hreal_add m d) ==> hreal_le m n [backward]
  proof
    now [sufficient]
      let d be hreal;
      thus hreal_le m (hreal_add m d) by REWRITE_TAC [HREAL_LE_ADD];
    end;
  qed by DISCH_THEN (CHOOSE_THEN SUBST1_TAC), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let HREAL_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n = m + p) <=> (n = p)`,
  ("@binding:realax.ml:1323:4:HREAL_EQ_ADD_LCANCEL:0", {miz|forall m n p. hreal_add m n = hreal_add m p <=> n = p
proof
  let m n p be hreal;
  hreal_add m n = hreal_add m p ==> n = p [forward] by REWRITE_TAC [HREAL_ADD_LCANCEL];
  n = p ==> hreal_add m n = hreal_add m p [backward]
  proof
    hreal_add m p = hreal_add m p [sufficient] by REFL_TAC;
  qed by DISCH_THEN SUBST1_TAC, sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let HREAL_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p = n + p) <=> (m = n)`,
  ("@binding:realax.ml:1328:4:HREAL_EQ_ADD_RCANCEL:0", {miz|forall m n p. hreal_add m p = hreal_add n p <=> m = n by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN REWRITE_TAC [HREAL_EQ_ADD_LCANCEL]);
|miz}));;

let HREAL_LE_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n <= m + p) <=> (n <= p)`,
  ("@binding:realax.ml:1332:4:HREAL_LE_ADD_LCANCEL:0", {miz|forall m n p. hreal_le (hreal_add m n) (hreal_add m p) <=> hreal_le n p by REWRITE_TAC [HREAL_LE_EXISTS_DEF; GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL];
|miz}));;

let HREAL_LE_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p <= n + p) <=> (m <= n)`,
  ("@binding:realax.ml:1337:4:HREAL_LE_ADD_RCANCEL:0", {miz|forall m n p. hreal_le (hreal_add m p) (hreal_add n p) <=> hreal_le m n by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN MATCH_ACCEPT_TAC HREAL_LE_ADD_LCANCEL);
|miz}));;

let HREAL_ADD_RID = Miz3_inline.prove
 (`!n. n + &0 = n`,
  ("@binding:realax.ml:1341:4:HREAL_ADD_RID:0", {miz|forall n. hreal_add n (& 0) = n by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN MATCH_ACCEPT_TAC HREAL_ADD_LID);
|miz}));;

let HREAL_ADD_RDISTRIB = Miz3_inline.prove
 (`!m n p. (m + n) * p = m * p + n * p`,
  ("@binding:realax.ml:1345:4:HREAL_ADD_RDISTRIB:0", {miz|forall m n p.
    hreal_mul (hreal_add m n) p =
    hreal_add (hreal_mul m p) (hreal_mul n p) by (ONCE_REWRITE_TAC [HREAL_MUL_SYM] THEN MATCH_ACCEPT_TAC HREAL_ADD_LDISTRIB);
|miz}));;

let HREAL_MUL_LZERO = Miz3_inline.prove
 (`!m. &0 * m = &0`,
  ("@binding:realax.ml:1349:4:HREAL_MUL_LZERO:0", {miz|forall m. hreal_mul (& 0) m = & 0
proof
  let m be hreal;
  hreal_add (& 0) (hreal_mul (& 1) m) =
  hreal_add (hreal_mul (& 0) m) (hreal_mul (& 1) m)
  ==> hreal_mul (& 0) m = & 0 [sufficient3] by (REWRITE_TAC [HREAL_EQ_ADD_RCANCEL] THEN DISCH_THEN ((o) ACCEPT_TAC SYM));
  hreal_mul (& 1) m = hreal_add (hreal_mul (& 0) m) (hreal_mul (& 1) m)
  ==> hreal_mul (& 0) m = & 0 [sufficient2] by GEN_REWRITE_TAC (funpow 2 LAND_CONV) [GSYM HREAL_ADD_LID], sufficient3;
  hreal_mul (hreal_add (& 0) (& 1)) m =
  hreal_add (hreal_mul (& 0) m) (hreal_mul (& 1) m)
  ==> hreal_mul (& 0) m = & 0 [sufficient] by REWRITE_TAC [HREAL_ADD_LID], sufficient2;
qed by MP_TAC
  (SPECL
     [`(hreal_of_num:num->hreal) 0`;
     `(hreal_of_num:num->hreal) 1`;
     `m:hreal`] HREAL_ADD_RDISTRIB), sufficient;
|miz}));;

let HREAL_MUL_RZERO = Miz3_inline.prove
 (`!m. m * &0 = &0`,
  ("@binding:realax.ml:1357:4:HREAL_MUL_RZERO:0", {miz|forall m. hreal_mul m (& 0) = & 0 by (ONCE_REWRITE_TAC [HREAL_MUL_SYM] THEN MATCH_ACCEPT_TAC HREAL_MUL_LZERO);
|miz}));;

let HREAL_ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  ("@binding:realax.ml:1361:4:HREAL_ADD_AC:0", {miz|parameter n m p be hreal;
hreal_add m n = hreal_add n m /\
hreal_add (hreal_add m n) p = hreal_add m (hreal_add n p) /\
hreal_add m (hreal_add n p) = hreal_add n (hreal_add m p)
proof
  hreal_add (hreal_add m n) = hreal_add (hreal_add n m) [sufficient2] by (AP_TERM_TAC THEN MATCH_ACCEPT_TAC HREAL_ADD_SYM);
  hreal_add (hreal_add m n) p = hreal_add (hreal_add n m) p [sufficient] by AP_THM_TAC, sufficient2;
qed by REWRITE_TAC [HREAL_ADD_ASSOC; EQT_INTRO (SPEC_ALL HREAL_ADD_SYM)], sufficient;
|miz}));;

let HREAL_LE_ADD2 = Miz3_inline.prove
 (`!a b c d. a <= b /\ c <= d ==> a + c <= b + d`,
  ("@binding:realax.ml:1368:4:HREAL_LE_ADD2:0", {miz|forall a b c d.
    hreal_le a b /\ hreal_le c d
    ==> hreal_le (hreal_add a c) (hreal_add b d)
proof
  let a b c d be hreal;
  (exists d. b = hreal_add a d) /\ (exists d'. d = hreal_add c d')
  ==> (exists d'. hreal_add b d = hreal_add (hreal_add a c) d') [sufficient]
  proof
    assume (exists d. b = hreal_add a d) /\ (exists d'. d = hreal_add c d') [given];
    consider d1 such that b = hreal_add a d1 [given_fact] by MESON_TAC, given;
    consider d2 such that d = hreal_add c d2 [given_fact2] by MESON_TAC, given;
    take hreal_add d1 d2;
  qed by ASM_REWRITE_TAC [HREAL_ADD_AC], given_fact, given_fact2;
qed by REWRITE_TAC [HREAL_LE_EXISTS_DEF], sufficient;
|miz}));;

let HREAL_LE_MUL_RCANCEL_IMP = Miz3_inline.prove
 (`!a b c. a <= b ==> a * c <= b * c`,
  ("@binding:realax.ml:1375:4:HREAL_LE_MUL_RCANCEL_IMP:0", {miz|forall a b c. hreal_le a b ==> hreal_le (hreal_mul a c) (hreal_mul b c)
proof
  let a b c be hreal;
  (exists d. b = hreal_add a d)
  ==> (exists d. hreal_mul b c = hreal_add (hreal_mul a c) d) [sufficient]
  proof
    now [sufficient2]
      let d be hreal;
      thus exists d'. hreal_mul (hreal_add a d) c = hreal_add (hreal_mul a c) d'
      proof
        take hreal_mul d c;
      qed by REWRITE_TAC [HREAL_ADD_RDISTRIB];
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `d:hreal` SUBST1_TAC), sufficient2;
qed by REWRITE_TAC [HREAL_LE_EXISTS_DEF], sufficient;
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
  ("@binding:realax.ml:1412:4:TREAL_EQ_REFL:0", {miz|forall x. x treal_eq x by REWRITE_TAC [FORALL_PAIR_THM; treal_eq];
|miz}));;

let TREAL_EQ_SYM = Miz3_inline.prove
 (`!x y. x treal_eq y <=> y treal_eq x`,
  ("@binding:realax.ml:1416:4:TREAL_EQ_SYM:0", {miz|forall x y. x treal_eq y <=> y treal_eq x by REWRITE_TAC [FORALL_PAIR_THM; treal_eq; EQ_SYM_EQ];
|miz}));;

let TREAL_EQ_TRANS = Miz3_inline.prove
 (`!x y z. x treal_eq y /\ y treal_eq z ==> x treal_eq z`,
  ("@binding:realax.ml:1420:4:TREAL_EQ_TRANS:0", {miz|forall x y z. x treal_eq y /\ y treal_eq z ==> x treal_eq z
proof
  forall p1 p2 p1' p2' p1'' p2''.
      hreal_add p1 p2' = hreal_add p1' p2 /\
      hreal_add p1' p2'' = hreal_add p1'' p2'
      ==> hreal_add p1 p2'' = hreal_add p1'' p2 [sufficient]
  proof
    let p1 p2 p1' p2' p1'' p2'' be hreal;
    hreal_add p2'' p1 = hreal_add p2 p1''
    ==> hreal_add p1 p2'' = hreal_add p1'' p2 [sufficient5] by DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [HREAL_ADD_SYM]));
    hreal_add p2'' (hreal_add p1 p2') = hreal_add p2 (hreal_add p1'' p2')
    ==> hreal_add p1 p2'' = hreal_add p1'' p2 [sufficient4] by REWRITE_TAC [HREAL_ADD_ASSOC; HREAL_EQ_ADD_RCANCEL], sufficient5;
    hreal_add (hreal_add p1' p2'') (hreal_add p1 p2') =
    hreal_add (hreal_add p1' p2) (hreal_add p1'' p2')
    ==> hreal_add p1 p2'' = hreal_add p1'' p2 [sufficient3] by REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL], sufficient4;
    hreal_add (hreal_add p1 p2') (hreal_add p1' p2'') =
    hreal_add (hreal_add p1' p2) (hreal_add p1'' p2')
    ==> hreal_add p1 p2'' = hreal_add p1'' p2 [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [HREAL_ADD_SYM], sufficient3;
  qed by DISCH_THEN
    ((o)
       ((o) ((o) MP_TAC MK_COMB)
          (f_f_ (AP_TERM `(hreal_add:hreal->hreal->hreal)`) I))
       CONJ_PAIR), sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_eq], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful to avoid unnecessary use of the equivalence relation.              *)
(* ------------------------------------------------------------------------- *)

let TREAL_EQ_AP = Miz3_inline.prove
 (`!x y. (x = y) ==> x treal_eq y`,
  ("@binding:realax.ml:1433:4:TREAL_EQ_AP:0", {miz|forall x y. x = y ==> x treal_eq y by SIMP_TAC [TREAL_EQ_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Commutativity properties for injector.                                    *)
(* ------------------------------------------------------------------------- *)

let TREAL_OF_NUM_EQ = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_eq treal_of_num n) <=> (m = n)`,
  ("@binding:realax.ml:1441:4:TREAL_OF_NUM_EQ:0", {miz|forall m n. treal_of_num m treal_eq treal_of_num n <=> m = n by REWRITE_TAC [treal_of_num; treal_eq; HREAL_OF_NUM_EQ; HREAL_ADD_RID];
|miz}));;

let TREAL_OF_NUM_LE = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_le treal_of_num n) <=> m <= n`,
  ("@binding:realax.ml:1445:4:TREAL_OF_NUM_LE:0", {miz|forall m n. treal_of_num m treal_le treal_of_num n <=> m <= n by REWRITE_TAC [treal_of_num; treal_le; HREAL_OF_NUM_LE; HREAL_ADD_RID];
|miz}));;

let TREAL_OF_NUM_ADD = Miz3_inline.prove
 (`!m n. (treal_of_num m treal_add treal_of_num n) treal_eq
         (treal_of_num(m + n))`,
  ("@binding:realax.ml:1449:4:TREAL_OF_NUM_ADD:0", {miz|!m n. (treal_of_num m treal_add treal_of_num n treal_eq treal_of_num (m + n)) by REWRITE_TAC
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
  ("@binding:realax.ml:1455:4:TREAL_OF_NUM_MUL:0", {miz|!m n. (treal_of_num m treal_mul treal_of_num n treal_eq treal_of_num (m * n)) by REWRITE_TAC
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
  ("@binding:realax.ml:1466:4:TREAL_ADD_SYM_EQ:0", {miz|forall x y. x treal_add y = y treal_add x by REWRITE_TAC [FORALL_PAIR_THM; treal_add; PAIR_EQ; HREAL_ADD_SYM];
|miz}));;

let TREAL_MUL_SYM_EQ = Miz3_inline.prove
 (`!x y. x treal_mul y = y treal_mul x`,
  ("@binding:realax.ml:1470:4:TREAL_MUL_SYM_EQ:0", {miz|forall x y. x treal_mul y = y treal_mul x by REWRITE_TAC [FORALL_PAIR_THM; treal_mul; HREAL_MUL_SYM; HREAL_ADD_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prove the properties of operations on representatives.                    *)
(* ------------------------------------------------------------------------- *)

let TREAL_ADD_SYM = Miz3_inline.prove
 (`!x y. (x treal_add y) treal_eq (y treal_add x)`,
  ("@binding:realax.ml:1478:4:TREAL_ADD_SYM:0", {miz|forall x y. x treal_add y treal_eq y treal_add x
proof
  let x y be hreal#hreal;
  x treal_add y = y treal_add x [sufficient] by MATCH_ACCEPT_TAC TREAL_ADD_SYM_EQ;
qed by MATCH_MP_TAC TREAL_EQ_AP, sufficient;
|miz}));;

let TREAL_ADD_ASSOC = Miz3_inline.prove
 (`!x y z. (x treal_add (y treal_add z)) treal_eq
           ((x treal_add y) treal_add z)`,
  ("@binding:realax.ml:1483:4:TREAL_ADD_ASSOC:0", {miz|forall x y z.
    x treal_add y treal_add z treal_eq (x treal_add y) treal_add z by SIMP_TAC [FORALL_PAIR_THM; TREAL_EQ_AP; treal_add; HREAL_ADD_ASSOC];
|miz}));;

let TREAL_ADD_LID = Miz3_inline.prove
 (`!x. ((treal_of_num 0) treal_add x) treal_eq x`,
  ("@binding:realax.ml:1488:4:TREAL_ADD_LID:0", {miz|forall x. treal_of_num 0 treal_add x treal_eq x by REWRITE_TAC
  [FORALL_PAIR_THM; treal_of_num; treal_add; treal_eq; HREAL_ADD_LID];
|miz}));;

let TREAL_ADD_LINV = Miz3_inline.prove
 (`!x. ((treal_neg x) treal_add x) treal_eq (treal_of_num 0)`,
  ("@binding:realax.ml:1493:4:TREAL_ADD_LINV:0", {miz|forall x. treal_neg x treal_add x treal_eq treal_of_num 0 by REWRITE_TAC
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
  ("@binding:realax.ml:1498:4:TREAL_MUL_SYM:0", {miz|forall x y. x treal_mul y treal_eq y treal_mul x by SIMP_TAC [TREAL_EQ_AP; TREAL_MUL_SYM_EQ];
|miz}));;

let TREAL_MUL_ASSOC = Miz3_inline.prove
 (`!x y z. (x treal_mul (y treal_mul z)) treal_eq
           ((x treal_mul y) treal_mul z)`,
  ("@binding:realax.ml:1502:4:TREAL_MUL_ASSOC:0", {miz|forall x y z.
    x treal_mul y treal_mul z treal_eq (x treal_mul y) treal_mul z by SIMP_TAC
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
  ("@binding:realax.ml:1508:4:TREAL_MUL_LID:0", {miz|forall x. treal_of_num 1 treal_mul x treal_eq x
proof
  forall p1 p2.
      hreal_add (hreal_add (hreal_mul (& 1) p1) (hreal_mul (& 0) p2)) p2 =
      hreal_add p1 (hreal_add (hreal_mul (& 1) p2) (hreal_mul (& 0) p1)) [sufficient] by REWRITE_TAC [HREAL_MUL_LZERO; HREAL_MUL_LID; HREAL_ADD_LID; HREAL_ADD_RID];
qed by SIMP_TAC [FORALL_PAIR_THM; treal_of_num; treal_mul; treal_eq], sufficient;
|miz}));;

let TREAL_ADD_LDISTRIB = Miz3_inline.prove
 (`!x y z. (x treal_mul (y treal_add z)) treal_eq
           ((x treal_mul y) treal_add (x treal_mul z))`,
  ("@binding:realax.ml:1513:4:TREAL_ADD_LDISTRIB:0", {miz|forall x y z.
    x treal_mul (y treal_add z) treal_eq
    x treal_mul y treal_add x treal_mul z by SIMP_TAC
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
  ("@binding:realax.ml:1519:4:TREAL_LE_REFL:0", {miz|forall x. x treal_le x by REWRITE_TAC [FORALL_PAIR_THM; treal_le; HREAL_LE_REFL];
|miz}));;

let TREAL_LE_ANTISYM = Miz3_inline.prove
 (`!x y. x treal_le y /\ y treal_le x <=> (x treal_eq y)`,
  ("@binding:realax.ml:1523:4:TREAL_LE_ANTISYM:0", {miz|forall x y. x treal_le y /\ y treal_le x <=> x treal_eq y by REWRITE_TAC [FORALL_PAIR_THM; treal_le; treal_eq; HREAL_LE_ANTISYM];
|miz}));;

let TREAL_LE_TRANS = Miz3_inline.prove
 (`!x y z. x treal_le y /\ y treal_le z ==> x treal_le z`,
  ("@binding:realax.ml:1527:4:TREAL_LE_TRANS:0", {miz|forall x y z. x treal_le y /\ y treal_le z ==> x treal_le z
proof
  forall p1 p2 p1' p2' p1'' p2''.
      hreal_le (hreal_add p1 p2') (hreal_add p1' p2) /\
      hreal_le (hreal_add p1' p2'') (hreal_add p1'' p2')
      ==> hreal_le (hreal_add p1 p2'') (hreal_add p1'' p2) [sufficient]
  proof
    let p1 p2 p1' p2' p1'' p2'' be hreal;
    hreal_le (hreal_add p2'' p1) (hreal_add p2 p1'')
    ==> hreal_le (hreal_add p1 p2'') (hreal_add p1'' p2) [sufficient5] by DISCH_THEN ((o) MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [HREAL_ADD_SYM]));
    hreal_le (hreal_add p2'' (hreal_add p1 p2'))
    (hreal_add p2 (hreal_add p1'' p2'))
    ==> hreal_le (hreal_add p1 p2'') (hreal_add p1'' p2) [sufficient4] by REWRITE_TAC [HREAL_ADD_ASSOC; HREAL_LE_ADD_RCANCEL], sufficient5;
    hreal_le (hreal_add (hreal_add p1' p2'') (hreal_add p1 p2'))
    (hreal_add (hreal_add p1' p2) (hreal_add p1'' p2'))
    ==> hreal_le (hreal_add p1 p2'') (hreal_add p1'' p2) [sufficient3] by REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL], sufficient4;
    hreal_le (hreal_add (hreal_add p1 p2') (hreal_add p1' p2''))
    (hreal_add (hreal_add p1' p2) (hreal_add p1'' p2'))
    ==> hreal_le (hreal_add p1 p2'') (hreal_add p1'' p2) [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [HREAL_ADD_SYM], sufficient3;
  qed by DISCH_THEN ((o) MP_TAC (MATCH_MP HREAL_LE_ADD2)), sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_le], sufficient;
|miz}));;

let TREAL_LE_TOTAL = Miz3_inline.prove
 (`!x y. x treal_le y \/ y treal_le x`,
  ("@binding:realax.ml:1536:4:TREAL_LE_TOTAL:0", {miz|forall x y. x treal_le y \/ y treal_le x by REWRITE_TAC [FORALL_PAIR_THM; treal_le; HREAL_LE_TOTAL];
|miz}));;

let TREAL_LE_LADD_IMP = Miz3_inline.prove
 (`!x y z. (y treal_le z) ==> (x treal_add y) treal_le (x treal_add z)`,
  ("@binding:realax.ml:1540:4:TREAL_LE_LADD_IMP:0", {miz|forall x y z. y treal_le z ==> x treal_add y treal_le x treal_add z
proof
  forall p2 p1' p2' p1'' p2''.
      hreal_le (hreal_add p1' p2'') (hreal_add p1'' p2')
      ==> hreal_le (hreal_add p1' (hreal_add p2 p2''))
          (hreal_add p1'' (hreal_add p2 p2')) [sufficient2] by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL]);
  forall p1 p2 p1' p2' p1'' p2''.
      hreal_le (hreal_add p1' p2'') (hreal_add p1'' p2')
      ==> hreal_le (hreal_add (hreal_add p1 p1') (hreal_add p2 p2''))
          (hreal_add (hreal_add p1 p1'') (hreal_add p2 p2')) [sufficient] by REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_LE_ADD_LCANCEL], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_le; treal_add], sufficient;
|miz}));;

let TREAL_LE_MUL = Miz3_inline.prove
 (`!x y. (treal_of_num 0) treal_le x /\ (treal_of_num 0) treal_le y
         ==> (treal_of_num 0) treal_le (x treal_mul y)`,
  ("@binding:realax.ml:1547:4:TREAL_LE_MUL:0", {miz|forall x y.
    treal_of_num 0 treal_le x /\ treal_of_num 0 treal_le y
    ==> treal_of_num 0 treal_le x treal_mul y
proof
  forall p1 p2 p1' p2'.
      hreal_le (hreal_add (& 0) p2) (hreal_add p1 (& 0)) /\
      hreal_le (hreal_add (& 0) p2') (hreal_add p1' (& 0))
      ==> hreal_le
          (hreal_add (& 0)
          (hreal_add (hreal_mul p1 p2') (hreal_mul p2 p1')))
          (hreal_add (hreal_add (hreal_mul p1 p1') (hreal_mul p2 p2'))
          (& 0)) [sufficient]
  proof
    let p1 p2 p1' p2' be hreal;
    hreal_le p2 p1 /\ hreal_le p2' p1'
    ==> hreal_le (hreal_add (hreal_mul p1 p2') (hreal_mul p2 p1'))
        (hreal_add (hreal_mul p1 p1') (hreal_mul p2 p2')) [sufficient2]
    proof
      now [sufficient3]
        assume hreal_le p2 p1 [hyp];
        thus hreal_le p2' p1'
        ==> hreal_le (hreal_add (hreal_mul p1 p2') (hreal_mul p2 p1'))
            (hreal_add (hreal_mul p1 p1') (hreal_mul p2 p2'))
        proof
          now [sufficient4]
            let d be hreal;
            thus hreal_le
            (hreal_add (hreal_mul p1 p2') (hreal_mul p2 (hreal_add p2' d)))
            (hreal_add (hreal_mul p1 (hreal_add p2' d)) (hreal_mul p2 p2'))
            proof
              hreal_le (hreal_mul p2 d) (hreal_mul p1 d) [sufficient7] by MATCH_MP_TAC HREAL_LE_MUL_RCANCEL_IMP, hyp;
              hreal_le (hreal_add (hreal_mul p2 p2') (hreal_mul p2 d))
              (hreal_add (hreal_mul p2 p2') (hreal_mul p1 d)) [sufficient6] by ASM_REWRITE_TAC [HREAL_LE_ADD_LCANCEL], hyp, sufficient7;
              hreal_le (hreal_add (hreal_mul p2 p2') (hreal_mul p2 d))
              (hreal_add (hreal_mul p1 d) (hreal_mul p2 p2')) [sufficient5] by GEN_REWRITE_TAC RAND_CONV [HREAL_ADD_SYM], hyp, sufficient6;
            qed by REWRITE_TAC [HREAL_ADD_LDISTRIB; HREAL_LE_ADD_LCANCEL; GSYM HREAL_ADD_ASSOC], sufficient5;
          end;
        qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (MATCH_MP HREAL_LE_EXISTS)), hyp, sufficient4;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient3;
  qed by REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_of_num; treal_le; treal_mul], sufficient;
|miz}));;

let TREAL_INV_0 = Miz3_inline.prove
 (`treal_inv (treal_of_num 0) treal_eq (treal_of_num 0)`,
  ("@binding:realax.ml:1560:4:TREAL_INV_0:0", {miz|treal_inv (treal_of_num 0) treal_eq treal_of_num 0 by REWRITE_TAC [treal_inv; treal_eq; treal_of_num];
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
  ("@binding:realax.ml:1594:4:TREAL_OF_NUM_WELLDEF:0", {miz|forall m n. m = n ==> treal_of_num m treal_eq treal_of_num n
proof
  let m n be num;
  treal_of_num n treal_eq treal_of_num n [sufficient] by MATCH_ACCEPT_TAC TREAL_EQ_REFL;
qed by DISCH_THEN SUBST1_TAC, sufficient;
|miz}));;

let TREAL_NEG_WELLDEF = Miz3_inline.prove
 (`!x1 x2. x1 treal_eq x2 ==> (treal_neg x1) treal_eq (treal_neg x2)`,
  ("@binding:realax.ml:1599:4:TREAL_NEG_WELLDEF:0", {miz|forall x1 x2. x1 treal_eq x2 ==> treal_neg x1 treal_eq treal_neg x2
proof
  forall p1 p2 p1' p2'.
      hreal_add p1 p2' = hreal_add p1' p2
      ==> hreal_add p2 p1' = hreal_add p2' p1 [sufficient]
  proof
    let p1 p2 p1' p2' be hreal;
    assume hreal_add p1 p2' = hreal_add p1' p2 [hyp];
  qed by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN ASM_REWRITE_TAC []), hyp;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_neg; treal_eq], sufficient;
|miz}));;

let TREAL_ADD_WELLDEFR = Miz3_inline.prove
 (`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_add y) treal_eq (x2 treal_add y)`,
  ("@binding:realax.ml:1604:4:TREAL_ADD_WELLDEFR:0", {miz|forall x1 x2 y.
    x1 treal_eq x2 ==> x1 treal_add y treal_eq x2 treal_add y
proof
  forall p1 p2 p1' p2' p1''.
      hreal_add p1 p2' = hreal_add p1' p2
      ==> hreal_add (hreal_add p1 p1'') p2' =
          hreal_add (hreal_add p1' p1'') p2 [sufficient2] by (ONCE_REWRITE_TAC [HREAL_ADD_SYM] THEN REWRITE_TAC [HREAL_EQ_ADD_RCANCEL; HREAL_ADD_ASSOC]);
  forall p1 p2 p1' p2' p1'' p2''.
      hreal_add p1 p2' = hreal_add p1' p2
      ==> hreal_add (hreal_add p1 p1'') (hreal_add p2' p2'') =
          hreal_add (hreal_add p1' p1'') (hreal_add p2 p2'') [sufficient] by REWRITE_TAC [HREAL_EQ_ADD_RCANCEL; HREAL_ADD_ASSOC], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_add; treal_eq], sufficient;
|miz}));;

let TREAL_ADD_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_add y1) treal_eq (x2 treal_add y2)`,
  ("@binding:realax.ml:1611:4:TREAL_ADD_WELLDEF:0", {miz|forall x1 x2 y1 y2.
    x1 treal_eq x2 /\ y1 treal_eq y2
    ==> x1 treal_add y1 treal_eq x2 treal_add y2
proof
  let x1 x2 y1 y2 be hreal#hreal;
  assume x1 treal_eq x2 /\ y1 treal_eq y2 [hyp];
  exists y. x1 treal_add y1 treal_eq y /\ y treal_eq x2 treal_add y2 [sufficient]
  proof
    take x1 treal_add y2;
    thus x1 treal_add y1 treal_eq x1 treal_add y2
    proof
      y1 treal_eq y2 [sufficient4] by ASM_REWRITE_TAC [], hyp;
      y1 treal_add x1 treal_eq y2 treal_add x1 [sufficient3] by MATCH_MP_TAC TREAL_ADD_WELLDEFR, sufficient4;
    qed by ONCE_REWRITE_TAC [TREAL_ADD_SYM_EQ], sufficient3;
    thus x1 treal_add y2 treal_eq x2 treal_add y2
    proof
      x1 treal_eq x2 [sufficient2] by ASM_REWRITE_TAC [], hyp;
    qed by MATCH_MP_TAC TREAL_ADD_WELLDEFR, sufficient2;
  end;
qed by MATCH_MP_TAC TREAL_EQ_TRANS, sufficient;
|miz}));;

let TREAL_MUL_WELLDEFR = Miz3_inline.prove
 (`!x1 x2 y. x1 treal_eq x2 ==> (x1 treal_mul y) treal_eq (x2 treal_mul y)`,
  ("@binding:realax.ml:1619:4:TREAL_MUL_WELLDEFR:0", {miz|forall x1 x2 y.
    x1 treal_eq x2 ==> x1 treal_mul y treal_eq x2 treal_mul y
proof
  forall p1 p2 p1' p2' p1'' p2''.
      hreal_add p1 p2' = hreal_add p1' p2
      ==> hreal_add (hreal_add (hreal_mul p1 p1'') (hreal_mul p2 p2''))
          (hreal_add (hreal_mul p1' p2'') (hreal_mul p2' p1'')) =
          hreal_add (hreal_add (hreal_mul p1' p1'') (hreal_mul p2' p2''))
          (hreal_add (hreal_mul p1 p2'') (hreal_mul p2 p1'')) [sufficient]
  proof
    let p1 p2 p1' p2' p1'' p2'' be hreal;
    hreal_add p1 p2' = hreal_add p1' p2
    ==> hreal_add (hreal_add (hreal_mul p1 p1'') (hreal_mul p2' p1''))
        (hreal_add (hreal_mul p2 p2'') (hreal_mul p1' p2'')) =
        hreal_add (hreal_add (hreal_mul p1' p1'') (hreal_mul p2 p1''))
        (hreal_add (hreal_mul p2' p2'') (hreal_mul p1 p2'')) [sufficient2]
    proof
      hreal_add p1 p2' = hreal_add p1' p2
      ==> hreal_add (hreal_mul (hreal_add p1 p2') p1'')
          (hreal_mul (hreal_add p2 p1') p2'') =
          hreal_add (hreal_mul (hreal_add p1' p2) p1'')
          (hreal_mul (hreal_add p2' p1) p2'') [sufficient3]
      proof
        assume hreal_add p1 p2' = hreal_add p1' p2 [hyp];
        hreal_mul (hreal_add p1' p2) p2'' = hreal_mul (hreal_add p1' p2) p2'' [sufficient7] by REFL_TAC;
        hreal_mul (hreal_add p1' p2) p2'' = hreal_mul (hreal_add p1 p2') p2'' [sufficient6] by POP_ASSUM SUBST1_TAC, hyp, sufficient7;
        hreal_mul (hreal_add p2 p1') p2'' = hreal_mul (hreal_add p2' p1) p2'' [sufficient5] by ONCE_REWRITE_TAC [HREAL_ADD_SYM], sufficient6;
        hreal_add (hreal_mul (hreal_add p1' p2) p1'')
        (hreal_mul (hreal_add p2 p1') p2'') =
        hreal_add (hreal_mul (hreal_add p1' p2) p1'')
        (hreal_mul (hreal_add p2' p1) p2'') [sufficient4] by AP_TERM_TAC, sufficient5;
      qed by ASM_REWRITE_TAC [], hyp, sufficient4;
    qed by REWRITE_TAC [GSYM HREAL_ADD_RDISTRIB], sufficient3;
  qed by ONCE_REWRITE_TAC
    [AC HREAL_ADD_AC
       `(hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (a:hreal) (b:hreal))
  ((hreal_add:hreal->hreal->hreal) (c:hreal) (d:hreal)) =
  (hreal_add:hreal->hreal->hreal)
  ((hreal_add:hreal->hreal->hreal) (a:hreal) (d:hreal))
  ((hreal_add:hreal->hreal->hreal) (b:hreal) (c:hreal))`], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; treal_mul; treal_eq], sufficient;
|miz}));;

let TREAL_MUL_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_mul y1) treal_eq (x2 treal_mul y2)`,
  ("@binding:realax.ml:1628:4:TREAL_MUL_WELLDEF:0", {miz|forall x1 x2 y1 y2.
    x1 treal_eq x2 /\ y1 treal_eq y2
    ==> x1 treal_mul y1 treal_eq x2 treal_mul y2
proof
  let x1 x2 y1 y2 be hreal#hreal;
  assume x1 treal_eq x2 /\ y1 treal_eq y2 [hyp];
  exists y. x1 treal_mul y1 treal_eq y /\ y treal_eq x2 treal_mul y2 [sufficient]
  proof
    take x1 treal_mul y2;
    thus x1 treal_mul y1 treal_eq x1 treal_mul y2
    proof
      y1 treal_eq y2 [sufficient4] by ASM_REWRITE_TAC [], hyp;
      y1 treal_mul x1 treal_eq y2 treal_mul x1 [sufficient3] by MATCH_MP_TAC TREAL_MUL_WELLDEFR, sufficient4;
    qed by ONCE_REWRITE_TAC [TREAL_MUL_SYM_EQ], sufficient3;
    thus x1 treal_mul y2 treal_eq x2 treal_mul y2
    proof
      x1 treal_eq x2 [sufficient2] by ASM_REWRITE_TAC [], hyp;
    qed by MATCH_MP_TAC TREAL_MUL_WELLDEFR, sufficient2;
  end;
qed by MATCH_MP_TAC TREAL_EQ_TRANS, sufficient;
|miz}));;

let TREAL_EQ_IMP_LE = Miz3_inline.prove
 (`!x y. x treal_eq y ==> x treal_le y`,
  ("@binding:realax.ml:1636:4:TREAL_EQ_IMP_LE:0", {miz|forall x y. x treal_eq y ==> x treal_le y by SIMP_TAC [FORALL_PAIR_THM; treal_eq; treal_le; HREAL_LE_REFL];
|miz}));;

let TREAL_LE_WELLDEF = Miz3_inline.prove
 (`!x1 x2 y1 y2. x1 treal_eq x2 /\ y1 treal_eq y2 ==>
     (x1 treal_le y1 <=> x2 treal_le y2)`,
  ("@binding:realax.ml:1640:4:TREAL_LE_WELLDEF:0", {miz|forall x1 x2 y1 y2.
    x1 treal_eq x2 /\ y1 treal_eq y2
    ==> (x1 treal_le y1 <=> x2 treal_le y2)
proof
  now [first]
    let y1 x1 x2 y2 be hreal#hreal;
    assume x1 treal_eq x2 [hyp];
    assume y1 treal_eq y2 [hyp2];
    assume x1 treal_le y1 [hyp3];
    thus x2 treal_le y2
    proof
      exists y. x2 treal_le y /\ y treal_le y2 [sufficient]
      proof
        take y1;
        thus x2 treal_le y1
        proof
          exists y. x2 treal_le y /\ y treal_le y1 [sufficient2]
          proof
            take x1;
            x2 treal_eq x1 [sufficient4] by (ONCE_REWRITE_TAC [TREAL_EQ_SYM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3;
            x2 treal_le x1 [sufficient3] by MATCH_MP_TAC TREAL_EQ_IMP_LE, sufficient4;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient3;
        qed by MATCH_MP_TAC TREAL_LE_TRANS, sufficient2;
        thus y1 treal_le y2 by MATCH_MP_TAC TREAL_EQ_IMP_LE, hyp2;
      end;
    qed by MATCH_MP_TAC TREAL_LE_TRANS, sufficient;
  end;
  now [second]
    let y2 x2 x1 y1 be hreal#hreal;
    assume x1 treal_eq x2 [hyp4];
    assume y1 treal_eq y2 [hyp5];
    assume x2 treal_le y2 [hyp6];
    thus x1 treal_le y1
    proof
      exists y. x1 treal_le y /\ y treal_le y1 [sufficient5]
      proof
        take y2;
        thus x1 treal_le y2
        proof
          exists y. x1 treal_le y /\ y treal_le y2 [sufficient7]
          proof
            take x2;
            x1 treal_le x2 [sufficient8] by MATCH_MP_TAC TREAL_EQ_IMP_LE, hyp4;
          qed by ASM_REWRITE_TAC [], hyp4, hyp5, hyp6, sufficient8;
        qed by MATCH_MP_TAC TREAL_LE_TRANS, sufficient7;
        thus y2 treal_le y1
        proof
          y2 treal_eq y1 [sufficient6] by (ONCE_REWRITE_TAC [TREAL_EQ_SYM] THEN ASM_REWRITE_TAC []), hyp4, hyp5, hyp6;
        qed by MATCH_MP_TAC TREAL_EQ_IMP_LE, sufficient6;
      end;
    qed by MATCH_MP_TAC TREAL_LE_TRANS, sufficient5;
  end;
qed by REPEAT (orelse_ STRIP_TAC EQ_TAC), first, second;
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
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)) =
                   (d:hreal)),
              (hreal_of_num:num->hreal) 0 treal_eq
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (hreal_add:hreal->hreal->hreal) (y2:hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)) =
                   (hreal_add:hreal->hreal->hreal) (y2:hreal) (d:hreal)),
              (hreal_of_num:num->hreal) 0 [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; TREAL_EQ_REFL]),15,23,27,29;
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)) =
                   (d:hreal)),
              (hreal_of_num:num->hreal) 0 treal_eq
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (hreal_add:hreal->hreal->hreal)
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal))
                   (y2:hreal) =
                   (hreal_add:hreal->hreal->hreal) (y2:hreal) (d:hreal)),
              (hreal_of_num:num->hreal) 0 [31] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC
  ((o) ((o) ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) BINDER_CONV) LAND_CONV)
  [HREAL_ADD_SYM]),15,23,27,29,30;
              (hreal_inv:hreal->hreal)
              (@(d:hreal).
                   (@(d:hreal).
                        (x1:hreal) =
                        (hreal_add:hreal->hreal->hreal) (x2:hreal)
                        (d:hreal)) =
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
                         (@(d:hreal).
                              (x1:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x2:hreal)
                              (d:hreal))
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
                          (@(d:hreal).
                               (x1:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (x2:hreal)
                               (d:hreal))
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
                       (@(d:hreal).
                            (x1:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x2:hreal)
                            (d:hreal)) =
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
                       (@(d:hreal).
                            (x1:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x2:hreal)
                            (d:hreal)) =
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
                         (@(d:hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d:hreal)) =
                         (d:hreal)) treal_eq
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (y1:hreal) =
                         (hreal_add:hreal->hreal->hreal)
                         ((hreal_add:hreal->hreal->hreal)
                          (@(d:hreal).
                               (x2:hreal) =
                               (hreal_add:hreal->hreal->hreal)
                               (x1:hreal)
                               (d:hreal))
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
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d:hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d:hreal))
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
                             (@(d:hreal).
                                  (x2:hreal) =
                                  (hreal_add:hreal->hreal->hreal)
                                  (x1:hreal)
                                  (d:hreal)) =
                             (d:hreal)) treal_eq
                        (hreal_inv:hreal->hreal)
                        (@(d:hreal).
                             (y1:hreal) =
                             (hreal_add:hreal->hreal->hreal)
                             ((hreal_add:hreal->hreal->hreal)
                              (@(d:hreal).
                                   (x2:hreal) =
                                   (hreal_add:hreal->hreal->hreal)
                                   (x1:hreal)
                                   (d:hreal))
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
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d:hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d:hreal))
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
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal)) =
                           (d:hreal)) treal_eq
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (y1:hreal) =
                           (hreal_add:hreal->hreal->hreal)
                           ((hreal_add:hreal->hreal->hreal)
                            (@(d:hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d:hreal))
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
                         (@(d:hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d:hreal)) =
                         (d:hreal)) treal_eq
                    (hreal_of_num:num->hreal) 0,
                    (hreal_inv:hreal->hreal)
                    (@(d:hreal).
                         (hreal_add:hreal->hreal->hreal)
                         (@(d:hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d:hreal))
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
                       (@(d:hreal).
                            (x2:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x1:hreal)
                            (d:hreal)) =
                       (d:hreal)) treal_eq
                  (hreal_of_num:num->hreal) 0,
                  (hreal_inv:hreal->hreal)
                  (@(d:hreal).
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (@(d:hreal).
                            (x2:hreal) =
                            (hreal_add:hreal->hreal->hreal) (x1:hreal)
                            (d:hreal)) =
                       (hreal_add:hreal->hreal->hreal) (y1:hreal)
                       (d:hreal)) [59]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [HREAL_EQ_ADD_LCANCEL; TREAL_EQ_REFL]),15,23,38,40,42,58;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) (funpow 3 RAND_CONV) BINDER_CONV) LAND_CONV)
  [HREAL_ADD_SYM]),15,23,38,40,42,58,59;
                (hreal_of_num:num->hreal) 0,
                (hreal_inv:hreal->hreal)
                (@(d:hreal).
                     (@(d:hreal).
                          (x2:hreal) =
                          (hreal_add:hreal->hreal->hreal) (x1:hreal)
                          (d:hreal)) =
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
                            (@(d:hreal).
                                 (x2:hreal) =
                                 (hreal_add:hreal->hreal->hreal)
                                 (x1:hreal)
                                 (d:hreal))
                           (y1:hreal))
                           (d:hreal)),
                      (hreal_of_num:num->hreal) 0
                 else (hreal_of_num:num->hreal) 0,
                      (hreal_inv:hreal->hreal)
                      (@(d:hreal).
                           (hreal_add:hreal->hreal->hreal)
                           (@(d:hreal).
                                (x2:hreal) =
                                (hreal_add:hreal->hreal->hreal)
                                (x1:hreal)
                                (d:hreal))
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
                         (@(d:hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d:hreal)) =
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
                         (@(d:hreal).
                              (x2:hreal) =
                              (hreal_add:hreal->hreal->hreal)
                              (x1:hreal)
                              (d:hreal)) =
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
  ("@binding:realax.ml:1814:4:REAL_HREAL_LEMMA1:0", {miz|exists r.
    (forall x. &0 <= x <=> (exists y. x = r y)) /\
    (forall y z. hreal_le y z <=> r y <= r z)
proof
  take \y. mk_real ((treal_eq) (y,& 0));
  (forall x. &0 <= x <=> (exists y. x = mk_real ((treal_eq) (y,& 0)))) /\
  (forall y z. hreal_le y z <=> y,& 0 treal_le z,& 0) [sufficient]
  proof
    forall x. &0 <= x <=> (exists y. x = mk_real ((treal_eq) (y,& 0))) [sufficient2]
    proof
      let x be real;
      &0 <= x ==> (exists y. x = mk_real ((treal_eq) (y,& 0))) [forward]
      proof
        ((exists x'. dest_real x = (treal_eq) x') <=>
         dest_real (mk_real (dest_real x)) = dest_real x)
        ==> &0 <= x
        ==> (exists y. x = mk_real ((treal_eq) (y,& 0))) [sufficient3]
        proof
          (exists x'. dest_real x = (treal_eq) x')
          ==> &0 <= x
          ==> (exists y. x = mk_real ((treal_eq) (y,& 0))) [sufficient4]
          proof
            now [sufficient5]
              let p be hreal#hreal;
              thus dest_real x = (treal_eq) p
              ==> &0 <= x
              ==> (exists y. x = mk_real ((treal_eq) (y,& 0)))
              proof
                mk_real (dest_real x) = mk_real ((treal_eq) p)
                ==> &0 <= x
                ==> (exists y. x = mk_real ((treal_eq) (y,& 0))) [sufficient6]
                proof
                  x = mk_real ((treal_eq) p)
                  ==> &0 <= x
                  ==> (exists y. x = mk_real ((treal_eq) (y,& 0))) [sufficient7]
                  proof
                    &0 <= mk_real ((treal_eq) p)
                    ==> (exists y. mk_real ((treal_eq) p) = mk_real ((treal_eq) (y,& 0))) [sufficient8]
                    proof
                      treal_of_num 0 treal_le p
                      ==> (exists y. mk_real ((treal_eq) p) = mk_real ((treal_eq) (y,& 0))) [sufficient9]
                      proof
                        treal_of_num 0 treal_le FST p,SND p
                        ==> (exists y.
                                 mk_real ((treal_eq) (FST p,SND p)) =
                                 mk_real ((treal_eq) (y,& 0))) [sufficient10]
                        proof
                          hreal_le (hreal_add (& 0) (SND p)) (hreal_add (FST p) (& 0))
                          ==> (exists y.
                                   mk_real ((treal_eq) (FST p,SND p)) =
                                   mk_real ((treal_eq) (y,& 0))) [sufficient11]
                          proof
                            hreal_le (SND p) (FST p)
                            ==> (exists y.
                                     mk_real ((treal_eq) (FST p,SND p)) =
                                     mk_real ((treal_eq) (y,& 0))) [sufficient12]
                            proof
                              now [sufficient13]
                                let d be hreal;
                                thus exists y.
                                    mk_real ((treal_eq) (hreal_add (SND p) d,SND p)) =
                                    mk_real ((treal_eq) (y,& 0))
                                proof
                                  take d;
                                  (treal_eq) (hreal_add (SND p) d,SND p) = (treal_eq) (d,& 0) [sufficient14]
                                  proof
                                    forall x. hreal_add (SND p) d,SND p treal_eq x <=> d,& 0 treal_eq x [sufficient15]
                                    proof
                                      now [sufficient16]
                                        let q be hreal#hreal;
                                        thus hreal_add (SND p) d,SND p treal_eq q <=> d,& 0 treal_eq q
                                        proof
                                          hreal_add d (SND q) = FST q <=>
                                          hreal_add d (SND q) = hreal_add (FST q) (& 0) [sufficient20] by REWRITE_TAC [HREAL_ADD_RID];
                                          hreal_add (hreal_add (SND p) d) (SND q) = hreal_add (SND p) (FST q) <=>
                                          hreal_add d (SND q) = hreal_add (FST q) (& 0) [sufficient19] by REWRITE_TAC [GSYM HREAL_ADD_ASSOC; HREAL_EQ_ADD_LCANCEL], sufficient20;
                                          hreal_add (hreal_add (SND p) d) (SND q) = hreal_add (FST q) (SND p) <=>
                                          hreal_add d (SND q) = hreal_add (FST q) (& 0) [sufficient18] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [HREAL_ADD_SYM], sufficient19;
                                          hreal_add (SND p) d,SND p treal_eq FST q,SND q <=>
                                          d,& 0 treal_eq FST q,SND q [sufficient17] by PURE_REWRITE_TAC [treal_eq], sufficient18;
                                        qed by SUBST1_TAC (GSYM (ISPEC `q:hreal#hreal` PAIR)), sufficient17;
                                      end;
                                    qed by X_GEN_TAC `q:hreal#hreal`, sufficient16;
                                  qed by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient15;
                                qed by AP_TERM_TAC, sufficient14;
                              end;
                            qed by DISCH_THEN
                              ((o) (X_CHOOSE_THEN `d:hreal` SUBST1_TAC)
                                 (MATCH_MP HREAL_LE_EXISTS)), sufficient13;
                          qed by PURE_REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID], sufficient12;
                        qed by PURE_REWRITE_TAC [treal_of_num; treal_le], sufficient11;
                      qed by SUBST1_TAC (GSYM (ISPEC `p:hreal#hreal` PAIR)), sufficient10;
                    qed by REWRITE_TAC [GSYM real_of_num_th; GSYM real_le_th], sufficient9;
                  qed by DISCH_THEN SUBST1_TAC, sufficient8;
                qed by REWRITE_TAC [fst real_tybij], sufficient7;
              qed by DISCH_THEN ((o) MP_TAC (AP_TERM `mk_real`)), sufficient6;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN `p:hreal#hreal` MP_TAC), sufficient5;
        qed by REWRITE_TAC [fst real_tybij], sufficient4;
      qed by MP_TAC
        (INST [(`dest_real x`, `r:hreal#hreal->bool`)]
           (snd real_tybij)), sufficient3;
      (exists y. x = mk_real ((treal_eq) (y,& 0))) ==> &0 <= x [backward]
      proof
        now [sufficient21]
          let y be hreal;
          thus &0 <= mk_real ((treal_eq) (y,& 0))
          proof
            hreal_le (& 0) y [sufficient24] by (GEN_REWRITE_TAC RAND_CONV [GSYM HREAL_ADD_LID] THEN REWRITE_TAC [HREAL_LE_ADD]);
            hreal_le (hreal_add (& 0) (& 0)) (hreal_add y (& 0)) [sufficient23] by REWRITE_TAC [HREAL_ADD_LID; HREAL_ADD_RID], sufficient24;
            treal_of_num 0 treal_le y,& 0 [sufficient22] by REWRITE_TAC [treal_of_num; treal_le], sufficient23;
          qed by REWRITE_TAC [GSYM real_of_num_th; GSYM real_le_th], sufficient22;
        end;
      qed by DISCH_THEN (CHOOSE_THEN SUBST1_TAC), sufficient21;
    qed by EQ_TAC, forward, backward;
  qed by REWRITE_TAC [treal_le; HREAL_ADD_LID; HREAL_ADD_RID], sufficient2;
qed by REWRITE_TAC [GSYM real_le_th], sufficient;
|miz}));;

let REAL_HREAL_LEMMA2 = Miz3_inline.prove
 (`?h r. (!x:hreal. h(r x) = x) /\
         (!x. &0 <= x ==> (r(h x) = x)) /\
         (!x:hreal. &0 <= r x) /\
         (!x y. x <= y <=> r x <= r y)`,
  ("@binding:realax.ml:1847:4:REAL_HREAL_LEMMA2:0", {miz|exists h r.
    (forall x. h (r x) = x) /\
    (forall x. &0 <= x ==> r (h x) = x) /\
    (forall x. &0 <= r x) /\
    (forall x y. hreal_le x y <=> r x <= r y)
proof
  now [sufficient]
    let r be hreal->real;
    assume forall x. &0 <= x <=> (exists y. x = r y) [hyp];
    assume forall y z. hreal_le y z <=> r y <= r z [hyp2];
    thus exists h r.
        (forall x. h (r x) = x) /\
        (forall x. &0 <= x ==> r (h x) = x) /\
        (forall x. &0 <= r x) /\
        (forall x y. hreal_le x y <=> r x <= r y)
    proof
      take \x. @y. x = r y;
      take r;
      (forall x. (@y. r x = r y) = x) /\
      (forall x. (exists y. x = r y) ==> r (@y. x = r y) = x) /\
      (forall x. exists y. r x = r y) [sufficient2]
      proof
        forall y z. r y = r z <=> y = z [fact] by ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM; GSYM HREAL_LE_ANTISYM], hyp2;
        forall x. (exists y. x = r y) ==> r (@y. x = r y) = x [sufficient3]
        proof
          let x be real;
        qed by DISCH_THEN ((o) ((o) ACCEPT_TAC SYM) SELECT_RULE), hyp, hyp2, fact;
      qed by ASM_REWRITE_TAC
        [GEN_REWRITE_RULE ((o) LAND_CONV BINDER_CONV) [EQ_SYM_EQ]
           (SPEC_ALL SELECT_REFL);
        GSYM EXISTS_REFL], hyp, hyp2, fact, sufficient3;
    qed by ASM_REWRITE_TAC [BETA_THM], hyp, hyp2, sufficient2;
  end;
qed by STRIP_ASSUME_TAC REAL_HREAL_LEMMA1, sufficient;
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
      (!(x:real).
           (P:real->bool) (x:real)
           ==> (real_le:real->real->bool) (x:real) (M:real))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (P:real->bool) (x:real)
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [2]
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
          (P:real->bool) (z:real)
          ==> (real_le:real->real->bool) (z:real)
              ((r:hreal->real) (B:hreal)) [32]
          proof
            assume (P:real->bool) (z:real) [33];
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (z:real)
            ==> (real_le:real->real->bool) (z:real)
                ((r:hreal->real) (B:hreal)) [34]
            proof
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (z:real) [35];
              (r:hreal->real) ((h:real->hreal) (z:real)) = (z:real) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,35,35;
              (P:real->bool)
              ((r:hreal->real) ((h:real->hreal) (z:real))) =
              (P:real->bool) (z:real) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,30,29,35,36;
              (P:real->bool) (z:real)
              ==> (P:real->bool)
                  ((r:hreal->real) ((h:real->hreal) (z:real))) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),5,4,3,10,9,8,7,30,29,35,37;
              (P:real->bool)
              ((r:hreal->real) ((h:real->hreal) (z:real))) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(P:real->bool) z")),5,4,3,10,9,8,7,30,29,33,35,38;
              (hreal_le:hreal->hreal->bool) ((h:real->hreal) (z:real))
              (B:hreal) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,33,35,39;
              (real_le:real->real->bool)
              ((r:hreal->real) ((h:real->hreal) (z:real)))
              ((r:hreal->real) (B:hreal)) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),5,4,3,10,9,8,7,30,29,33,35,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ANTE_RES_THEN ((o) SUBST1_TAC SYM) (ASSUME (parse_term "&0 <= z"))),5,4,3,10,9,8,7,30,29,33,35,41;
            (real_le:real->real->bool) (z:real)
            ((real_of_num:num->real)0)
            ==> (real_le:real->real->bool) (z:real)
                ((r:hreal->real) (B:hreal)) [42]
            proof
              assume (real_le:real->real->bool) (z:real)
                     ((real_of_num:num->real)0) [43];
              (real_le:real->real->bool) (z:real)
              ((real_of_num:num->real)0) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((r:hreal->real) (B:hreal)) [44]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,33,43;
              ?(y:real).
                  (real_le:real->real->bool) (z:real) (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((r:hreal->real) (B:hreal)) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0")),5,4,3,10,9,8,7,30,29,33,43,44;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,10,9,8,7,30,29,33,43,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPECL [parse_term "&0"; parse_term "z:real"] REAL_LE_TOTAL)),5,4,3,10,9,8,7,30,29,33,34,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,30,29,32;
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
          (!(x:real).
               (P:real->bool) (x:real)
               ==> (real_le:real->real->bool) (x:real) (C:real))
          ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
              (C:real) [48]
          proof
            assume !(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real) (C:real) [49];
            (real_le:real->real->bool) (x:real) (C:real) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,49,5;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_le:real->real->bool) (x:real) (C:real) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,49,50;
            ?(y:real).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real) /\
                (real_le:real->real->bool) (y:real) (C:real) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),5,4,3,10,9,8,7,30,29,49,51;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (C:real) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,10,9,8,7,30,29,49,52;
            (r:hreal->real) ((h:real->hreal) (C:real)) = (C:real) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,49,53;
            !(x:hreal).
                (P:real->bool) ((r:hreal->real) (x:hreal))
                ==> (real_le:real->real->bool)
                    ((r:hreal->real) (x:hreal))
                    ((r:hreal->real) ((h:real->hreal) (C:real))) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(r:hreal->real)(h C) = C")
  (fun th -> ASM_REWRITE_TAC [th])),5,4,3,10,9,8,7,30,29,49,54;
            !(x:hreal).
                (P:real->bool) ((r:hreal->real) (x:hreal))
                ==> (hreal_le:hreal->hreal->bool) (x:hreal)
                    ((h:real->hreal) (C:real)) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,49,55;
            (hreal_le:hreal->hreal->bool) (B:hreal)
            ((h:real->hreal) (C:real)) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,10,9,8,7,30,29,49,56;
            (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
            ((r:hreal->real) ((h:real->hreal) (C:real))) =
            (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
            (C:real) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,10,9,8,7,30,29,49,54;
            (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
            ((r:hreal->real) ((h:real->hreal) (C:real)))
            ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
                (C:real) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,10,9,8,7,30,29,49,58;
            (hreal_le:hreal->hreal->bool) (B:hreal)
            ((h:real->hreal) (C:real))
            ==> (real_le:real->real->bool) ((r:hreal->real) (B:hreal))
                (C:real) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,9,8,7,30,29,49,59;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(hreal_le:hreal->hreal->bool) (B:hreal) ((h:real->hreal) (C:real))")
  MP_TAC),5,4,3,10,9,8,7,30,29,49,57,60;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,10,9,8,7,30,29,48;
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
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,10,9,8,7,65;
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
      (!(x:real).
           (P:real->bool) (x:real)
           ==> (real_le:real->real->bool) (x:real) (M:real))
      ==> (P:real->bool) (x:real)
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [2]
  proof
    let M x be real;
    let P be real->bool;
    assume !(x:real).
               (P:real->bool) (x:real)
               ==> (real_le:real->real->bool) (x:real) (M:real) [3];
    assume (P:real->bool) (x:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(M:real).
             (!(x:real).
                  (P:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (x:real) (M:real)) /\
             (!(M':real).
                  (!(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real)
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
             (!(x:real).
                  (P:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (x:real) (M:real)) /\
             (!(M':real).
                  (!(x:real).
                       (P:real->bool) (x:real)
                       ==> (real_le:real->real->bool) (x:real)
                           (M':real))
                  ==> (real_le:real->real->bool) (M:real) (M':real))) [11]
    proof
      assume (real_le:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [12];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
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
              (!(x:real).
                   (P:real->bool) (x:real)
                   ==> (real_le:real->real->bool) (x:real) (M':real))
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
              (P:real->bool)
              ((real_add:real->real->real) (z:real) (x:real))
              ==> (real_le:real->real->bool) (z:real)
                  ((real_sub:real->real->real) (M':real) (x:real)) [40]
              proof
                assume (P:real->bool)
                       ((real_add:real->real->real) (z:real) (x:real)) [41];
                (real_le:real->real->bool)
                ((real_add:real->real->real) (z:real) (x:real))
                (M':real) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,12,14,27,26,38,41,41;
                (real_add:real->real->real) (z:real)
                ((real_of_num:num->real)0) =
                (z:real) [43]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID]),4,3,12,14,27,26,38,41;
                (real_add:real->real->real) (z:real)
                ((real_add:real->real->real) (x:real)
                ((real_neg:real->real) (x:real))) =
                (z:real) [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV]),4,3,12,14,27,26,38,41,43;
                (real_add:real->real->real)
                ((real_add:real->real->real) (z:real) (x:real))
                ((real_neg:real->real) (x:real)) =
                (z:real) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),4,3,12,14,27,26,38,41,44;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_add:real->real->real) (z:real) (x:real))
                ((real_neg:real->real) (x:real))) =
                (real_le:real->real->bool) (z:real) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,12,14,27,26,38,41,45;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_add:real->real->real) (z:real) (x:real))
                ((real_neg:real->real) (x:real)))
                ((real_add:real->real->real) (M':real)
                ((real_neg:real->real) (x:real))) =
                (real_le:real->real->bool) (z:real)
                ((real_add:real->real->real) (M':real)
                ((real_neg:real->real) (x:real))) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),4,3,12,14,27,26,38,41,46;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_add:real->real->real) (z:real) (x:real))
                ((real_neg:real->real) (x:real)))
                ((real_add:real->real->real) (M':real)
                ((real_neg:real->real) (x:real)))
                ==> (real_le:real->real->bool) (z:real)
                    ((real_add:real->real->real) (M':real)
                    ((real_neg:real->real) (x:real))) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,12,14,27,26,38,41,47;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_add:real->real->real) (z:real) (x:real))
                ((real_neg:real->real) (x:real)))
                ((real_add:real->real->real) (M':real)
                ((real_neg:real->real) (x:real)))
                ==> (real_le:real->real->bool) (z:real)
                    ((real_sub:real->real->real) (M':real) (x:real)) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sub]),4,3,12,14,27,26,38,41,48;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_neg:real->real) (x:real))
                ((real_add:real->real->real) (z:real) (x:real)))
                ((real_add:real->real->real)
                 ((real_neg:real->real) (x:real))
                (M':real))
                ==> (real_le:real->real->bool) (z:real)
                    ((real_sub:real->real->real) (M':real) (x:real)) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,14,27,26,38,41,49;
                (real_le:real->real->bool)
                ((real_add:real->real->real) (z:real) (x:real))
                (M':real)
                ==> (real_le:real->real->bool) (z:real)
                    ((real_sub:real->real->real) (M':real) (x:real)) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "--x"))) (MATCH_MP REAL_LE_LADD_IMP))),4,3,12,14,27,26,38,41,50;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_le:real->real->bool) ((real_add:real->real->real) (z:real) (x:real))\n(M':real)")
  MP_TAC),4,3,12,14,27,26,38,41,42,51;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,12,14,27,26,38,40;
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
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M':real))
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
                 (!(x:real).
                      (P:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M:real)) /\
                 (!(M':real).
                      (!(x:real).
                           (P:real->bool) (x:real)
                           ==> (real_le:real->real->bool) (x:real)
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
                 (!(x:real).
                      (P:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M:real)) /\
                 (!(M':real).
                      (!(x:real).
                           (P:real->bool) (x:real)
                           ==> (real_le:real->real->bool) (x:real)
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
                 (!(x:real).
                      (P:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M:real)) /\
                 (!(M':real).
                      (!(x:real).
                           (P:real->bool) (x:real)
                           ==> (real_le:real->real->bool) (x:real)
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
                 (!(x:real).
                      (P:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M:real)) /\
                 (!(M':real).
                      (!(x:real).
                           (P:real->bool) (x:real)
                           ==> (real_le:real->real->bool) (x:real)
                               (M':real))
                      ==> (real_le:real->real->bool) (M:real) (M':real))) [66]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (BETA_TAC)),4,3,12,14,65;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\(y:real). (P:real->bool) ((real_add:real->real->real) (y:real) (x:real))")
     REAL_COMPLETE_SOMEPOS)),4,3,12,14,66;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real)))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LID]),4,3,12,13;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      ((real_of_num:num->real)0))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [68]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,3,12,67;
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      (x:real))
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      ((real_of_num:num->real)0))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
                             (M':real))
                    ==> (real_le:real->real->bool) (M:real) (M':real))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LINV]),4,3,12,68;
      (!(x':real).
           (real_le:real->real->bool)
           ((real_add:real->real->real) (x':real) (x:real))
           ((real_add:real->real->real) (x':real)
           ((real_of_num:num->real)0)))
      ==> (?(M:real).
               (!(x:real).
                    (P:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (x:real) (M:real)) /\
               (!(M':real).
                    (!(x:real).
                         (P:real->bool) (x:real)
                         ==> (real_le:real->real->bool) (x:real)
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

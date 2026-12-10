(* ========================================================================= *)
(* Natural number arithmetic.                                                *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*                 (c) Copyright, Marco Maggesi 2015                         *)
(*      (c) Copyright, Andrea Gabrielli, Marco Maggesi 2017-2018             *)
(*                (c) Copyright, Mario Carneiro 2020                         *)
(* ========================================================================= *)

needs "recursion.ml";;

(* ------------------------------------------------------------------------- *)
(* Note: all the following proofs are intuitionistic and intensional, except *)
(* for the least number principle num_WOP.                                   *)
(* (And except the arith rewrites at the end; these could be done that way   *)
(* but they use the conditional anyway.) In fact, one could very easily      *)
(* write a "decider" returning P \/ ~P for quantifier-free P.                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("<",(12,"right"));;
parse_as_infix("<=",(12,"right"));;
parse_as_infix(">",(12,"right"));;
parse_as_infix(">=",(12,"right"));;

parse_as_infix("+",(16,"right"));;
parse_as_infix("-",(18,"left"));;
parse_as_infix("*",(20,"right"));;
parse_as_infix("EXP",(24,"left"));;

parse_as_infix("DIV",(22,"left"));;
parse_as_infix("MOD",(22,"left"));;

(* ------------------------------------------------------------------------- *)
(* The predecessor function.                                                 *)
(* ------------------------------------------------------------------------- *)

let PRE = new_recursive_definition num_RECURSION
 `(PRE 0 = 0) /\
  (!n. PRE (SUC n) = n)`;;

(* ------------------------------------------------------------------------- *)
(* Addition.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ADD = new_recursive_definition num_RECURSION
 `(!n. 0 + n = n) /\
  (!m n. (SUC m) + n = SUC(m + n))`;;

let ADD_0 = Miz3_inline.prove
 (`!m. m + 0 = m`,
  ("@binding:arith.ml:52:4:ADD_0:0", {miz|!(m:num). (m:num) + 0 = (m:num) [1]
proof
  0 + 0 = 0 [2] by ASM_REWRITE_TAC [ADD];
  !(m:num).
      (m:num) + 0 = (m:num)
      ==> (SUC:num->num) (m:num) + 0 = (SUC:num->num) (m:num) [3]
  proof
    let m be num;
    assume (m:num) + 0 = (m:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_SUC = Miz3_inline.prove
 (`!m n. m + (SUC n) = SUC(m + n)`,
  ("@binding:arith.ml:56:4:ADD_SUC:0", {miz|!(m:num) (n:num).
    (m:num) + (SUC:num->num) (n:num) =
    (SUC:num->num) ((m:num) + (n:num)) [1]
proof
  !(n:num). 0 + (SUC:num->num) (n:num) = (SUC:num->num) (0 + (n:num)) [2]
    by ASM_REWRITE_TAC [ADD];
  !(m:num).
      (!(n:num).
           (m:num) + (SUC:num->num) (n:num) =
           (SUC:num->num) ((m:num) + (n:num)))
      ==> (!(n:num).
               (SUC:num->num) (m:num) + (SUC:num->num) (n:num) =
               (SUC:num->num) ((SUC:num->num) (m:num) + (n:num))) [3]
  proof
    let m be num;
    assume !(n:num).
               (m:num) + (SUC:num->num) (n:num) =
               (SUC:num->num) ((m:num) + (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_CLAUSES = Miz3_inline.prove
 (`(!n. 0 + n = n) /\
   (!m. m + 0 = m) /\
   (!m n. (SUC m) + n = SUC(m + n)) /\
   (!m n. m + (SUC n) = SUC(m + n))`,
  ("@binding:arith.ml:60:4:ADD_CLAUSES:0", {miz|(!(n:num). 0 + (n:num) = (n:num)) /\
(!(m:num). (m:num) + 0 = (m:num)) /\
(!(m:num) (n:num).
     (SUC:num->num) (m:num) + (n:num) =
     (SUC:num->num) ((m:num) + (n:num))) /\
(!(m:num) (n:num).
     (m:num) + (SUC:num->num) (n:num) =
     (SUC:num->num) ((m:num) + (n:num))) [1] by REWRITE_TAC [ADD; ADD_0; ADD_SUC];
|miz}));;

let ADD_SYM = Miz3_inline.prove
 (`!m n. m + n = n + m`,
  ("@binding:arith.ml:67:4:ADD_SYM:0", {miz|!(m:num) (n:num). (m:num) + (n:num) = (n:num) + (m:num) [1]
proof
  !(n:num). 0 + (n:num) = (n:num) + 0 [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES];
  !(m:num).
      (!(n:num). (m:num) + (n:num) = (n:num) + (m:num))
      ==> (!(n:num).
               (SUC:num->num) (m:num) + (n:num) =
               (n:num) + (SUC:num->num) (m:num)) [3]
  proof
    let m be num;
    assume !(n:num). (m:num) + (n:num) = (n:num) + (m:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_ASSOC = Miz3_inline.prove
 (`!m n p. m + (n + p) = (m + n) + p`,
  ("@binding:arith.ml:71:4:ADD_ASSOC:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) + (n:num) + (p:num) = ((m:num) + (n:num)) + (p:num) [1]
proof
  !(n:num) (p:num). 0 + (n:num) + (p:num) = (0 + (n:num)) + (p:num) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES];
  !(m:num).
      (!(n:num) (p:num).
           (m:num) + (n:num) + (p:num) = ((m:num) + (n:num)) + (p:num))
      ==> (!(n:num) (p:num).
               (SUC:num->num) (m:num) + (n:num) + (p:num) =
               ((SUC:num->num) (m:num) + (n:num)) + (p:num)) [3]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) + (n:num) + (p:num) =
               ((m:num) + (n:num)) + (p:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  ("@binding:arith.ml:75:4:ADD_AC:0", {miz|parameter n m p be num;
(m:num) + (n:num) = (n:num) + (m:num) /\
((m:num) + (n:num)) + (p:num) = (m:num) + (n:num) + (p:num) /\
(m:num) + (n:num) + (p:num) = (n:num) + (m:num) + (p:num) [1] by MESON_TAC [ADD_ASSOC; ADD_SYM];
|miz}));;

let ADD_EQ_0 = Miz3_inline.prove
 (`!m n. (m + n = 0) <=> (m = 0) /\ (n = 0)`,
  ("@binding:arith.ml:81:4:ADD_EQ_0:0", {miz|!(m:num) (n:num).
    ((m:num) + (n:num) = 0) = ((m:num) = 0 /\ (n:num) = 0) [1]
proof
  (0 + 0 = 0) = (0 = 0 /\ 0 = 0) [2]
    by REWRITE_TAC [ADD_CLAUSES; NOT_SUC];
  !(n:num).
      (0 + (n:num) = 0) = (0 = 0 /\ (n:num) = 0)
      ==> (0 + (SUC:num->num) (n:num) = 0) =
          (0 = 0 /\ (SUC:num->num) (n:num) = 0) [3]
  proof
    let n be num;
    assume (0 + (n:num) = 0) = (0 = 0 /\ (n:num) = 0) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]),4;
  !(m:num).
      (!(n:num).
           ((m:num) + (n:num) = 0) = ((m:num) = 0 /\ (n:num) = 0))
      ==> ((SUC:num->num) (m:num) + 0 = 0) =
          ((SUC:num->num) (m:num) = 0 /\ 0 = 0) [5]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) + (n:num) = 0) = ((m:num) = 0 /\ (n:num) = 0) [6];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]),6;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) + (n:num) = 0) =
      ((SUC:num->num) (m:num) = 0 /\ (n:num) = 0)
      ==> (!(n':num).
               ((m:num) + (n':num) = 0) = ((m:num) = 0 /\ (n':num) = 0))
      ==> ((SUC:num->num) (m:num) + (SUC:num->num) (n:num) = 0) =
          ((SUC:num->num) (m:num) = 0 /\ (SUC:num->num) (n:num) = 0) [7]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) + (n:num) = 0) =
           ((SUC:num->num) (m:num) = 0 /\ (n:num) = 0) [8];
    assume !(n:num).
               ((m:num) + (n:num) = 0) = ((m:num) = 0 /\ (n:num) = 0) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; NOT_SUC]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n = m + p) <=> (n = p)`,
  ("@binding:arith.ml:85:4:EQ_ADD_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (n:num) = (m:num) + (p:num)) = (n:num) = (p:num) [1]
proof
  !(n:num) (p:num). (0 + (n:num) = 0 + (p:num)) = (n:num) = (p:num) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ];
  !(m:num).
      (!(n:num) (p:num).
           ((m:num) + (n:num) = (m:num) + (p:num)) = (n:num) = (p:num))
      ==> (!(n:num) (p:num).
               ((SUC:num->num) (m:num) + (n:num) =
                (SUC:num->num) (m:num) + (p:num)) =
               (n:num) =
               (p:num)) [3]
  proof
    let m be num;
    assume !(n:num) (p:num).
               ((m:num) + (n:num) = (m:num) + (p:num)) =
               (n:num) =
               (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p = n + p) <=> (m = n)`,
  ("@binding:arith.ml:89:4:EQ_ADD_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (p:num) = (n:num) + (p:num)) = (m:num) = (n:num) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) + (m:num) = (p:num) + (n:num)) = (m:num) = (n:num) [2]
    by MATCH_ACCEPT_TAC EQ_ADD_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let EQ_ADD_LCANCEL_0 = Miz3_inline.prove
 (`!m n. (m + n = m) <=> (n = 0)`,
  ("@binding:arith.ml:93:4:EQ_ADD_LCANCEL_0:0", {miz|!(m:num) (n:num). ((m:num) + (n:num) = (m:num)) = (n:num) = 0 [1]
proof
  !(n:num). (0 + (n:num) = 0) = (n:num) = 0 [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ];
  !(m:num).
      (!(n:num). ((m:num) + (n:num) = (m:num)) = (n:num) = 0)
      ==> (!(n:num).
               ((SUC:num->num) (m:num) + (n:num) =
                (SUC:num->num) (m:num)) =
               (n:num) =
               0) [3]
  proof
    let m be num;
    assume !(n:num). ((m:num) + (n:num) = (m:num)) = (n:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EQ_ADD_RCANCEL_0 = Miz3_inline.prove
 (`!m n. (m + n = n) <=> (m = 0)`,
  ("@binding:arith.ml:97:4:EQ_ADD_RCANCEL_0:0", {miz|!(m:num) (n:num). ((m:num) + (n:num) = (n:num)) = (m:num) = 0 [1]
proof
  !(m:num) (n:num). ((n:num) + (m:num) = (n:num)) = (m:num) = 0 [2]
    by MATCH_ACCEPT_TAC EQ_ADD_LCANCEL_0;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now define "bitwise" binary representation of numerals.                   *)
(* ------------------------------------------------------------------------- *)

let BIT0 = Miz3_inline.prove
 (`!n. BIT0 n = n + n`,
  ("@binding:arith.ml:105:4:BIT0:0", {miz|!(n:num). (BIT0:num->num) (n:num) = (n:num) + (n:num) [1]
proof
  (BIT0:num->num) 0 = 0 + 0 [2]
    by ASM_REWRITE_TAC [BIT0_DEF; ADD_CLAUSES];
  !(n:num).
      (BIT0:num->num) (n:num) = (n:num) + (n:num)
      ==> (BIT0:num->num) ((SUC:num->num) (n:num)) =
          (SUC:num->num) (n:num) + (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (BIT0:num->num) (n:num) = (n:num) + (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [BIT0_DEF; ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BIT1 = Miz3_inline.prove
 (`!n. BIT1 n = SUC(n + n)`,
  ("@binding:arith.ml:109:4:BIT1:0", {miz|!(n:num). (BIT1:num->num) (n:num) = (SUC:num->num) ((n:num) + (n:num)) [1] by REWRITE_TAC [BIT1_DEF; BIT0];
|miz}));;

let BIT0_THM = Miz3_inline.prove
 (`!n. NUMERAL (BIT0 n) = NUMERAL n + NUMERAL n`,
  ("@binding:arith.ml:113:4:BIT0_THM:0", {miz|!(n:num).
    (NUMERAL:num->num) ((BIT0:num->num) (n:num)) =
    (NUMERAL:num->num) (n:num) + (NUMERAL:num->num) (n:num) [1] by REWRITE_TAC [NUMERAL; BIT0];
|miz}));;

let BIT1_THM = Miz3_inline.prove
 (`!n. NUMERAL (BIT1 n) = SUC(NUMERAL n + NUMERAL n)`,
  ("@binding:arith.ml:117:4:BIT1_THM:0", {miz|!(n:num).
    (NUMERAL:num->num) ((BIT1:num->num) (n:num)) =
    (SUC:num->num)
    ((NUMERAL:num->num) (n:num) + (NUMERAL:num->num) (n:num)) [1] by REWRITE_TAC [NUMERAL; BIT1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Following is handy before num_CONV arrives.                               *)
(* ------------------------------------------------------------------------- *)

let ONE = Miz3_inline.prove
 (`1 = SUC 0`,
  ("@binding:arith.ml:125:4:ONE:0", {miz|1 = (SUC:num->num) 0 [1] by REWRITE_TAC [BIT1; REWRITE_RULE [NUMERAL] ADD_CLAUSES; NUMERAL];
|miz}));;

let TWO = Miz3_inline.prove
 (`2 = SUC 1`,
  ("@binding:arith.ml:129:4:TWO:0", {miz|2 = (SUC:num->num) 1 [1] by REWRITE_TAC [BIT0; BIT1; REWRITE_RULE [NUMERAL] ADD_CLAUSES; NUMERAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* One immediate consequence.                                                *)
(* ------------------------------------------------------------------------- *)

let ADD1 = Miz3_inline.prove
 (`!m. SUC m = m + 1`,
  ("@binding:arith.ml:137:4:ADD1:0", {miz|!(m:num). (SUC:num->num) (m:num) = (m:num) + 1 [1] by REWRITE_TAC [BIT1_THM; ADD_CLAUSES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let MULT = new_recursive_definition num_RECURSION
 `(!n. 0 * n = 0) /\
  (!m n. (SUC m) * n = (m * n) + n)`;;

let MULT_0 = Miz3_inline.prove
 (`!m. m * 0 = 0`,
  ("@binding:arith.ml:149:4:MULT_0:0", {miz|!(m:num). (m:num) * 0 = 0 [1]
proof
  0 * 0 = 0 [2] by ASM_REWRITE_TAC [MULT; ADD_CLAUSES];
  !(m:num). (m:num) * 0 = 0 ==> (SUC:num->num) (m:num) * 0 = 0 [3]
  proof
    let m be num;
    assume (m:num) * 0 = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT; ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MULT_SUC = Miz3_inline.prove
 (`!m n. m * (SUC n) = m + (m * n)`,
  ("@binding:arith.ml:153:4:MULT_SUC:0", {miz|!(m:num) (n:num).
    (m:num) * (SUC:num->num) (n:num) = (m:num) + (m:num) * (n:num) [1]
proof
  !(n:num). 0 * (SUC:num->num) (n:num) = 0 + 0 * (n:num) [2]
    by ASM_REWRITE_TAC [MULT; ADD_CLAUSES; ADD_ASSOC];
  !(m:num).
      (!(n:num).
           (m:num) * (SUC:num->num) (n:num) =
           (m:num) + (m:num) * (n:num))
      ==> (!(n:num).
               (SUC:num->num) (m:num) * (SUC:num->num) (n:num) =
               (SUC:num->num) (m:num) +
               (SUC:num->num) (m:num) * (n:num)) [3]
  proof
    let m be num;
    assume !(n:num).
               (m:num) * (SUC:num->num) (n:num) =
               (m:num) + (m:num) * (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT; ADD_CLAUSES; ADD_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MULT_CLAUSES = Miz3_inline.prove
 (`(!n. 0 * n = 0) /\
   (!m. m * 0 = 0) /\
   (!n. 1 * n = n) /\
   (!m. m * 1 = m) /\
   (!m n. (SUC m) * n = (m * n) + n) /\
   (!m n. m * (SUC n) = m + (m * n))`,
  ("@binding:arith.ml:157:4:MULT_CLAUSES:0", {miz|(!(n:num). 0 * (n:num) = 0) /\
(!(m:num). (m:num) * 0 = 0) /\
(!(n:num). 1 * (n:num) = (n:num)) /\
(!(m:num). (m:num) * 1 = (m:num)) /\
(!(m:num) (n:num).
     (SUC:num->num) (m:num) * (n:num) = (m:num) * (n:num) + (n:num)) /\
(!(m:num) (n:num).
     (m:num) * (SUC:num->num) (n:num) = (m:num) + (m:num) * (n:num)) [1] by REWRITE_TAC [BIT1_THM; MULT; MULT_0; MULT_SUC; ADD_CLAUSES];
|miz}));;

let MULT_SYM = Miz3_inline.prove
 (`!m n. m * n = n * m`,
  ("@binding:arith.ml:166:4:MULT_SYM:0", {miz|!(m:num) (n:num). (m:num) * (n:num) = (n:num) * (m:num) [1]
proof
  !(n:num). 0 * (n:num) = (n:num) * 0 [2]
    by ASM_REWRITE_TAC [MULT_CLAUSES; EQT_INTRO (SPEC_ALL ADD_SYM)];
  !(m:num).
      (!(n:num). (m:num) * (n:num) = (n:num) * (m:num))
      ==> (!(n:num).
               (SUC:num->num) (m:num) * (n:num) =
               (n:num) * (SUC:num->num) (m:num)) [3]
  proof
    let m be num;
    assume !(n:num). (m:num) * (n:num) = (n:num) * (m:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; EQT_INTRO (SPEC_ALL ADD_SYM)]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LEFT_ADD_DISTRIB = Miz3_inline.prove
 (`!m n p. m * (n + p) = (m * n) + (m * p)`,
  ("@binding:arith.ml:170:4:LEFT_ADD_DISTRIB:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) * ((n:num) + (p:num)) =
    (m:num) * (n:num) + (m:num) * (p:num) [1]
proof
  let m be num;
  !(p:num). (m:num) * (0 + (p:num)) = (m:num) * 0 + (m:num) * (p:num) [2]
    by ASM_REWRITE_TAC [ADD; MULT_CLAUSES; ADD_ASSOC];
  !(n:num).
      (!(p:num).
           (m:num) * ((n:num) + (p:num)) =
           (m:num) * (n:num) + (m:num) * (p:num))
      ==> (!(p:num).
               (m:num) * ((SUC:num->num) (n:num) + (p:num)) =
               (m:num) * (SUC:num->num) (n:num) + (m:num) * (p:num)) [3]
  proof
    let n be num;
    assume !(p:num).
               (m:num) * ((n:num) + (p:num)) =
               (m:num) * (n:num) + (m:num) * (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD; MULT_CLAUSES; ADD_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let RIGHT_ADD_DISTRIB = Miz3_inline.prove
 (`!m n p. (m + n) * p = (m * p) + (n * p)`,
  ("@binding:arith.ml:174:4:RIGHT_ADD_DISTRIB:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (n:num)) * (p:num) =
    (m:num) * (p:num) + (n:num) * (p:num) [1]
proof
  !(m:num) (n:num) (p:num).
      (p:num) * ((m:num) + (n:num)) =
      (p:num) * (m:num) + (p:num) * (n:num) [2]
    by MATCH_ACCEPT_TAC LEFT_ADD_DISTRIB;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),2;
|miz}));;

let MULT_ASSOC = Miz3_inline.prove
 (`!m n p. m * (n * p) = (m * n) * p`,
  ("@binding:arith.ml:178:4:MULT_ASSOC:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) * (n:num) * (p:num) = ((m:num) * (n:num)) * (p:num) [1]
proof
  !(n:num) (p:num). 0 * (n:num) * (p:num) = (0 * (n:num)) * (p:num) [2]
    by ASM_REWRITE_TAC [MULT_CLAUSES; RIGHT_ADD_DISTRIB];
  !(m:num).
      (!(n:num) (p:num).
           (m:num) * (n:num) * (p:num) = ((m:num) * (n:num)) * (p:num))
      ==> (!(n:num) (p:num).
               (SUC:num->num) (m:num) * (n:num) * (p:num) =
               ((SUC:num->num) (m:num) * (n:num)) * (p:num)) [3]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) * (n:num) * (p:num) =
               ((m:num) * (n:num)) * (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; RIGHT_ADD_DISTRIB]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MULT_AC = Miz3_inline.prove
 (`(m * n = n * m) /\
   ((m * n) * p = m * (n * p)) /\
   (m * (n * p) = n * (m * p))`,
  ("@binding:arith.ml:182:4:MULT_AC:0", {miz|parameter n m p be num;
(m:num) * (n:num) = (n:num) * (m:num) /\
((m:num) * (n:num)) * (p:num) = (m:num) * (n:num) * (p:num) /\
(m:num) * (n:num) * (p:num) = (n:num) * (m:num) * (p:num) [1] by MESON_TAC [MULT_ASSOC; MULT_SYM];
|miz}));;

let MULT_EQ_0 = Miz3_inline.prove
 (`!m n. (m * n = 0) <=> (m = 0) \/ (n = 0)`,
  ("@binding:arith.ml:188:4:MULT_EQ_0:0", {miz|!(m:num) (n:num).
    ((m:num) * (n:num) = 0) = ((m:num) = 0 \/ (n:num) = 0) [1]
proof
  (0 * 0 = 0) = (0 = 0 \/ 0 = 0) [2]
    by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC];
  !(n:num).
      (0 * (n:num) = 0) = (0 = 0 \/ (n:num) = 0)
      ==> (0 * (SUC:num->num) (n:num) = 0) =
          (0 = 0 \/ (SUC:num->num) (n:num) = 0) [3]
  proof
    let n be num;
    assume (0 * (n:num) = 0) = (0 = 0 \/ (n:num) = 0) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC]),4;
  !(m:num).
      (!(n:num).
           ((m:num) * (n:num) = 0) = ((m:num) = 0 \/ (n:num) = 0))
      ==> ((SUC:num->num) (m:num) * 0 = 0) =
          ((SUC:num->num) (m:num) = 0 \/ 0 = 0) [5]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) * (n:num) = 0) = ((m:num) = 0 \/ (n:num) = 0) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC]),6;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) * (n:num) = 0) =
      ((SUC:num->num) (m:num) = 0 \/ (n:num) = 0)
      ==> (!(n':num).
               ((m:num) * (n':num) = 0) = ((m:num) = 0 \/ (n':num) = 0))
      ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) = 0) =
          ((SUC:num->num) (m:num) = 0 \/ (SUC:num->num) (n:num) = 0) [7]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) * (n:num) = 0) =
           ((SUC:num->num) (m:num) = 0 \/ (n:num) = 0) [8];
    assume !(n:num).
               ((m:num) * (n:num) = 0) = ((m:num) = 0 \/ (n:num) = 0) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let EQ_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n = m * p) <=> (m = 0) \/ (n = p)`,
  ("@binding:arith.ml:192:4:EQ_MULT_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (n:num) = (m:num) * (p:num)) =
    ((m:num) = 0 \/ (n:num) = (p:num)) [1]
proof
  !(n:num) (p:num).
      (0 * (n:num) = 0 * (p:num)) = (0 = 0 \/ (n:num) = (p:num)) [2]
    by REWRITE_TAC [MULT_CLAUSES; NOT_SUC];
  !(m:num).
      (!(n:num) (p:num).
           ((m:num) * (n:num) = (m:num) * (p:num)) =
           ((m:num) = 0 \/ (n:num) = (p:num)))
      ==> (!(n:num) (p:num).
               ((SUC:num->num) (m:num) * (n:num) =
                (SUC:num->num) (m:num) * (p:num)) =
               ((SUC:num->num) (m:num) = 0 \/ (n:num) = (p:num))) [3]
  proof
    let m be num;
    assume !(n:num) (p:num).
               ((m:num) * (n:num) = (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n:num) = (p:num)) [4];
    ((m:num) * 0 + 0 = (m:num) * 0 + 0) = 0 = 0 [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC]),4;
    !(p:num).
        ((m:num) * 0 + 0 = (m:num) * (p:num) + (p:num)) = 0 = (p:num)
        ==> ((m:num) * 0 + 0 =
             (m:num) * (SUC:num->num) (p:num) + (SUC:num->num) (p:num)) =
            0 =
            (SUC:num->num) (p:num) [6]
    proof
      let p be num;
      assume ((m:num) * 0 + 0 = (m:num) * (p:num) + (p:num)) =
             0 =
             (p:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC]),4,7;
    !(n:num).
        (!(p:num).
             ((m:num) * (n:num) + (n:num) =
              (m:num) * (p:num) + (p:num)) =
             (n:num) =
             (p:num))
        ==> ((m:num) * (SUC:num->num) (n:num) + (SUC:num->num) (n:num) =
             (m:num) * 0 + 0) =
            (SUC:num->num) (n:num) =
            0 [8]
    proof
      let n be num;
      assume !(p:num).
                 ((m:num) * (n:num) + (n:num) =
                  (m:num) * (p:num) + (p:num)) =
                 (n:num) =
                 (p:num) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC]),4,9;
    !(n:num) (p:num).
        ((m:num) * (SUC:num->num) (n:num) + (SUC:num->num) (n:num) =
         (m:num) * (p:num) + (p:num)) =
        (SUC:num->num) (n:num) =
        (p:num)
        ==> (!(p':num).
                 ((m:num) * (n:num) + (n:num) =
                  (m:num) * (p':num) + (p':num)) =
                 (n:num) =
                 (p':num))
        ==> ((m:num) * (SUC:num->num) (n:num) + (SUC:num->num) (n:num) =
             (m:num) * (SUC:num->num) (p:num) + (SUC:num->num) (p:num)) =
            (SUC:num->num) (n:num) =
            (SUC:num->num) (p:num) [10]
    proof
      let n p be num;
      assume ((m:num) * (SUC:num->num) (n:num) + (SUC:num->num) (n:num) =
              (m:num) * (p:num) + (p:num)) =
             (SUC:num->num) (n:num) =
             (p:num) [11];
      assume !(p:num).
                 ((m:num) * (n:num) + (n:num) =
                  (m:num) * (p:num) + (p:num)) =
                 (n:num) =
                 (p:num) [12];
      ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) =
       (SUC:num->num) (((m:num) + (m:num) * (p:num)) + (p:num))) =
      (SUC:num->num) (n:num) =
      (SUC:num->num) (p:num) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [SUC_INJ; GSYM ADD_ASSOC; EQ_ADD_LCANCEL]),4,12,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC]),4,12,11,13;
    !(n:num) (p:num).
        ((m:num) * (n:num) + (n:num) = (m:num) * (p:num) + (p:num)) =
        (n:num) =
        (p:num) [14]
      by MIZ3_HOL_BRANCHES [""] 4 (REPEAT INDUCT_TAC),4,5,6,8,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_CLAUSES; NOT_SUC]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EQ_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p = n * p) <=> (m = n) \/ (p = 0)`,
  ("@binding:arith.ml:199:4:EQ_MULT_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (p:num) = (n:num) * (p:num)) =
    ((m:num) = (n:num) \/ (p:num) = 0) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) * (m:num) = (p:num) * (n:num)) =
      ((p:num) = 0 \/ (m:num) = (n:num)) [2]
    by MATCH_ACCEPT_TAC EQ_MULT_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM; DISJ_SYM]),2;
|miz}));;

let MULT_2 = Miz3_inline.prove
 (`!n. 2 * n = n + n`,
  ("@binding:arith.ml:203:4:MULT_2:0", {miz|!(n:num). 2 * (n:num) = (n:num) + (n:num) [1]
proof
  let n be num;
qed by REWRITE_TAC [BIT0_THM; MULT_CLAUSES; RIGHT_ADD_DISTRIB];
|miz}));;

let MULT_EQ_1 = Miz3_inline.prove
 (`!m n. (m * n = 1) <=> (m = 1) /\ (n = 1)`,
  ("@binding:arith.ml:207:4:MULT_EQ_1:0", {miz|!(m:num) (n:num).
    ((m:num) * (n:num) = 1) = ((m:num) = 1 /\ (n:num) = 1) [1]
proof
  (0 * 0 = 1) = (0 = 1 /\ 0 = 1) [2]
    by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC];
  !(n:num).
      (0 * (n:num) = 1) = (0 = 1 /\ (n:num) = 1)
      ==> (0 * (SUC:num->num) (n:num) = 1) =
          (0 = 1 /\ (SUC:num->num) (n:num) = 1) [3]
  proof
    let n be num;
    assume (0 * (n:num) = 1) = (0 = 1 /\ (n:num) = 1) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC]),4;
  !(n:num). (0 * (n:num) = 1) = (0 = 1 /\ (n:num) = 1) [5]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  !(m:num).
      (!(n:num).
           ((m:num) * (n:num) = 1) = ((m:num) = 1 /\ (n:num) = 1))
      ==> (!(n:num).
               ((SUC:num->num) (m:num) * (n:num) = 1) =
               ((SUC:num->num) (m:num) = 1 /\ (n:num) = 1)) [6]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) * (n:num) = 1) = ((m:num) = 1 /\ (n:num) = 1) [7];
    ((SUC:num->num) (m:num) * 0 = 1) =
    ((SUC:num->num) (m:num) = 1 /\ 0 = 1) [8]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC]),7;
    !(n:num).
        ((SUC:num->num) (m:num) * (n:num) = 1) =
        ((SUC:num->num) (m:num) = 1 /\ (n:num) = 1)
        ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) = 1) =
            ((SUC:num->num) (m:num) = 1 /\ (SUC:num->num) (n:num) = 1) [9]
    proof
      let n be num;
      assume ((SUC:num->num) (m:num) * (n:num) = 1) =
             ((SUC:num->num) (m:num) = 1 /\ (n:num) = 1) [10];
      (((m:num) = 0 /\ ((m:num) = 0 \/ (n:num) = 0)) /\ (n:num) = 0) =
      ((m:num) = 0 /\ (n:num) = 0) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC TAUT),7,10;
      ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) =
       (SUC:num->num) 0) =
      ((SUC:num->num) (m:num) = (SUC:num->num) 0 /\
       (SUC:num->num) (n:num) = (SUC:num->num) 0) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUC_INJ; ADD_EQ_0; MULT_EQ_0]),7,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC]),7,10,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Exponentiation.                                                           *)
(* ------------------------------------------------------------------------- *)

let EXP = new_recursive_definition num_RECURSION
 `(!m. m EXP 0 = 1) /\
  (!m n. m EXP (SUC n) = m * (m EXP n))`;;

let EXP_EQ_0 = Miz3_inline.prove
 (`!m n. (m EXP n = 0) <=> (m = 0) /\ ~(n = 0)`,
  ("@binding:arith.ml:222:4:EXP_EQ_0:0", {miz|!(m:num) (n:num).
    ((m:num) EXP (n:num) = 0) = ((m:num) = 0 /\ ~((n:num) = 0)) [1]
proof
  (0 EXP 0 = 0) = (0 = 0 /\ ~(0 = 0)) [2] by ASM_REWRITE_TAC
  [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0];
  !(n:num).
      (0 EXP (n:num) = 0) = (0 = 0 /\ ~((n:num) = 0))
      ==> (0 EXP (SUC:num->num) (n:num) = 0) =
          (0 = 0 /\ ~((SUC:num->num) (n:num) = 0)) [3]
  proof
    let n be num;
    assume (0 EXP (n:num) = 0) = (0 = 0 /\ ~((n:num) = 0)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0]),4;
  !(m:num).
      (!(n:num).
           ((m:num) EXP (n:num) = 0) = ((m:num) = 0 /\ ~((n:num) = 0)))
      ==> ((SUC:num->num) (m:num) EXP 0 = 0) =
          ((SUC:num->num) (m:num) = 0 /\ ~(0 = 0)) [5]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) EXP (n:num) = 0) =
               ((m:num) = 0 /\ ~((n:num) = 0)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0]),6;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) EXP (n:num) = 0) =
      ((SUC:num->num) (m:num) = 0 /\ ~((n:num) = 0))
      ==> (!(n':num).
               ((m:num) EXP (n':num) = 0) =
               ((m:num) = 0 /\ ~((n':num) = 0)))
      ==> ((SUC:num->num) (m:num) EXP (SUC:num->num) (n:num) = 0) =
          ((SUC:num->num) (m:num) = 0 /\ ~((SUC:num->num) (n:num) = 0)) [7]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) EXP (n:num) = 0) =
           ((SUC:num->num) (m:num) = 0 /\ ~((n:num) = 0)) [8];
    assume !(n:num).
               ((m:num) EXP (n:num) = 0) =
               ((m:num) = 0 /\ ~((n:num) = 0)) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let EXP_EQ_1 = Miz3_inline.prove
 (`!x n. x EXP n = 1 <=> x = 1 \/ n = 0`,
  ("@binding:arith.ml:227:4:EXP_EQ_1:0", {miz|!(x:num) (n:num).
    ((x:num) EXP (n:num) = 1) = ((x:num) = 1 \/ (n:num) = 0) [1]
proof
  let x be num;
  ((x:num) EXP 0 = 1) = ((x:num) = 1 \/ 0 = 0) [2]
    by ASM_REWRITE_TAC [EXP; MULT_EQ_1; NOT_SUC];
  !(n:num).
      ((x:num) EXP (n:num) = 1) = ((x:num) = 1 \/ (n:num) = 0)
      ==> ((x:num) EXP (SUC:num->num) (n:num) = 1) =
          ((x:num) = 1 \/ (SUC:num->num) (n:num) = 0) [3]
  proof
    let n be num;
    assume ((x:num) EXP (n:num) = 1) = ((x:num) = 1 \/ (n:num) = 0) [4];
    ((x:num) = 1 /\ ((x:num) = 1 \/ (n:num) = 0)) = (x:num) = 1 [5]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; MULT_EQ_1; NOT_SUC]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_ZERO = Miz3_inline.prove
 (`!n. 0 EXP n = if n = 0 then 1 else 0`,
  ("@binding:arith.ml:232:4:EXP_ZERO:0", {miz|!(n:num). 0 EXP (n:num) = (if (n:num) = 0 then 1 else 0) [1]
proof
  let n be num;
  (n:num) = 0 ==> 0 EXP (n:num) = 1 [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1]),3;
  ~((n:num) = 0) ==> 0 EXP (n:num) = 0 [4]
  proof
    assume ~((n:num) = 0) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1]),5;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let EXP_ADD = Miz3_inline.prove
 (`!m n p. m EXP (n + p) = (m EXP n) * (m EXP p)`,
  ("@binding:arith.ml:236:4:EXP_ADD:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) EXP ((n:num) + (p:num)) =
    (m:num) EXP (n:num) * (m:num) EXP (p:num) [1]
proof
  let m be num;
  let n be num;
  (m:num) EXP ((n:num) + 0) = (m:num) EXP (n:num) * (m:num) EXP 0 [2]
    by ASM_REWRITE_TAC [EXP; ADD_CLAUSES; MULT_CLAUSES; MULT_AC];
  !(p:num).
      (m:num) EXP ((n:num) + (p:num)) =
      (m:num) EXP (n:num) * (m:num) EXP (p:num)
      ==> (m:num) EXP ((n:num) + (SUC:num->num) (p:num)) =
          (m:num) EXP (n:num) * (m:num) EXP (SUC:num->num) (p:num) [3]
  proof
    let p be num;
    assume (m:num) EXP ((n:num) + (p:num)) =
           (m:num) EXP (n:num) * (m:num) EXP (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP; ADD_CLAUSES; MULT_CLAUSES; MULT_AC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_ONE = Miz3_inline.prove
 (`!n. 1 EXP n = 1`,
  ("@binding:arith.ml:241:4:EXP_ONE:0", {miz|!(n:num). 1 EXP (n:num) = 1 [1]
proof
  1 EXP 0 = 1 [2] by ASM_REWRITE_TAC [EXP; MULT_CLAUSES];
  !(n:num). 1 EXP (n:num) = 1 ==> 1 EXP (SUC:num->num) (n:num) = 1 [3]
  proof
    let n be num;
    assume 1 EXP (n:num) = 1 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_1 = Miz3_inline.prove
 (`!n. n EXP 1 = n`,
  ("@binding:arith.ml:245:4:EXP_1:0", {miz|!(n:num). (n:num) EXP 1 = (n:num) [1] by REWRITE_TAC [ONE; EXP; MULT_CLAUSES; ADD_CLAUSES];
|miz}));;

let EXP_2 = Miz3_inline.prove
 (`!n. n EXP 2 = n * n`,
  ("@binding:arith.ml:249:4:EXP_2:0", {miz|!(n:num). (n:num) EXP 2 = (n:num) * (n:num) [1] by REWRITE_TAC [BIT0_THM; BIT1_THM; EXP; EXP_ADD; MULT_CLAUSES; ADD_CLAUSES];
|miz}));;

let MULT_EXP = Miz3_inline.prove
 (`!p m n. (m * n) EXP p = m EXP p * n EXP p`,
  ("@binding:arith.ml:253:4:MULT_EXP:0", {miz|!(p:num) (m:num) (n:num).
    ((m:num) * (n:num)) EXP (p:num) =
    (m:num) EXP (p:num) * (n:num) EXP (p:num) [1]
proof
  !(m:num) (n:num).
      ((m:num) * (n:num)) EXP 0 = (m:num) EXP 0 * (n:num) EXP 0 [2]
    by ASM_REWRITE_TAC [EXP; MULT_CLAUSES; MULT_AC];
  !(p:num).
      (!(m:num) (n:num).
           ((m:num) * (n:num)) EXP (p:num) =
           (m:num) EXP (p:num) * (n:num) EXP (p:num))
      ==> (!(m:num) (n:num).
               ((m:num) * (n:num)) EXP (SUC:num->num) (p:num) =
               (m:num) EXP (SUC:num->num) (p:num) *
               (n:num) EXP (SUC:num->num) (p:num)) [3]
  proof
    let p be num;
    assume !(m:num) (n:num).
               ((m:num) * (n:num)) EXP (p:num) =
               (m:num) EXP (p:num) * (n:num) EXP (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP; MULT_CLAUSES; MULT_AC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_MULT = Miz3_inline.prove
 (`!m n p. m EXP (n * p) = (m EXP n) EXP p`,
  ("@binding:arith.ml:257:4:EXP_MULT:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) EXP ((n:num) * (p:num)) = (m:num) EXP (n:num) EXP (p:num) [1]
proof
  let m be num;
  1 EXP 0 = 1 [2] by ASM_REWRITE_TAC [EXP; MULT_CLAUSES];
  !(p:num). 1 EXP (p:num) = 1 ==> 1 EXP (SUC:num->num) (p:num) = 1 [3]
  proof
    let p be num;
    assume 1 EXP (p:num) = 1 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP; MULT_CLAUSES]),4;
  !(p:num). 1 EXP (p:num) = 1 [5]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  !(p:num). 1 = 1 EXP (p:num) [6]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),5;
  !(p:num). (m:num) EXP (0 * (p:num)) = (m:num) EXP 0 EXP (p:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [EXP_ADD; EXP; MULT_CLAUSES]),6;
  !(n:num).
      (!(p:num).
           (m:num) EXP ((n:num) * (p:num)) =
           (m:num) EXP (n:num) EXP (p:num))
      ==> (!(p:num).
               (m:num) EXP ((SUC:num->num) (n:num) * (p:num)) =
               (m:num) EXP (SUC:num->num) (n:num) EXP (p:num)) [8]
  proof
    let n be num;
    assume !(p:num).
               (m:num) EXP ((n:num) * (p:num)) =
               (m:num) EXP (n:num) EXP (p:num) [9];
    !(p:num).
        (m:num) EXP (n:num) EXP (p:num) * (m:num) EXP (p:num) =
        (m:num) EXP (p:num) * (m:num) EXP (n:num) EXP (p:num) [10]
      by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC MULT_SYM),9;
    !(p:num).
        (m:num) EXP (n:num) EXP (p:num) * (m:num) EXP (p:num) =
        ((m:num) * (m:num) EXP (n:num)) EXP (p:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_EXP]),9,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP_ADD; EXP; MULT_CLAUSES]),9,11;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

let EXP_EXP = Miz3_inline.prove
 (`!x m n. (x EXP m) EXP n = x EXP (m * n)`,
  ("@binding:arith.ml:265:4:EXP_EXP:0", {miz|!(x:num) (m:num) (n:num).
    (x:num) EXP (m:num) EXP (n:num) = (x:num) EXP ((m:num) * (n:num)) [1] by REWRITE_TAC [EXP_MULT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define the orderings recursively too.                                     *)
(* ------------------------------------------------------------------------- *)

let LE = new_recursive_definition num_RECURSION
 `(!m. (m <= 0) <=> (m = 0)) /\
  (!m n. (m <= SUC n) <=> (m = SUC n) \/ (m <= n))`;;

let LT = new_recursive_definition num_RECURSION
 `(!m. (m < 0) <=> F) /\
  (!m n. (m < SUC n) <=> (m = n) \/ (m < n))`;;

let GE = new_definition
  `m >= n <=> n <= m`;;

let GT = new_definition
  `m > n <=> n < m`;;

(* ------------------------------------------------------------------------- *)
(* Maximum and minimum of natural numbers.                                   *)
(* ------------------------------------------------------------------------- *)

let MAX = new_definition
  `!m n. MAX m n = if m <= n then n else m`;;

let MIN = new_definition
  `!m n. MIN m n = if m <= n then m else n`;;

(* ------------------------------------------------------------------------- *)
(* Step cases.                                                               *)
(* ------------------------------------------------------------------------- *)

let LE_SUC_LT = Miz3_inline.prove
 (`!m n. (SUC m <= n) <=> (m < n)`,
  ("@binding:arith.ml:301:4:LE_SUC_LT:0", {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) <= (n:num)) = ((m:num) < (n:num)) [1]
proof
  let m be num;
  ((SUC:num->num) (m:num) <= 0) = ((m:num) < 0) [2]
    by ASM_REWRITE_TAC [LE; LT; NOT_SUC; SUC_INJ];
  !(n:num).
      ((SUC:num->num) (m:num) <= (n:num)) = ((m:num) < (n:num))
      ==> ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) =
          ((m:num) < (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume ((SUC:num->num) (m:num) <= (n:num)) = ((m:num) < (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE; LT; NOT_SUC; SUC_INJ]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_SUC_LE = Miz3_inline.prove
 (`!m n. (m < SUC n) <=> (m <= n)`,
  ("@binding:arith.ml:305:4:LT_SUC_LE:0", {miz|!(m:num) (n:num).
    ((m:num) < (SUC:num->num) (n:num)) = ((m:num) <= (n:num)) [1]
proof
  let m be num;
  ((m:num) = 0 \/ (m:num) < 0) = (m:num) = 0 [2] by REWRITE_TAC [LT];
  ((m:num) < (SUC:num->num) 0) = ((m:num) <= 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [LT; LE]),2;
  !(n:num).
      ((m:num) < (SUC:num->num) (n:num)) = ((m:num) <= (n:num))
      ==> ((m:num) < (SUC:num->num) ((SUC:num->num) (n:num))) =
          ((m:num) <= (SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume ((m:num) < (SUC:num->num) (n:num)) = ((m:num) <= (n:num)) [5];
    ((m:num) = (SUC:num->num) (n:num) \/
     (m:num) < (SUC:num->num) (n:num)) =
    ((m:num) = (SUC:num->num) (n:num) \/ (m:num) <= (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [LT; LE]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let LE_SUC = Miz3_inline.prove
 (`!m n. (SUC m <= SUC n) <=> (m <= n)`,
  ("@binding:arith.ml:310:4:LE_SUC:0", {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) =
    ((m:num) <= (n:num)) [1] by REWRITE_TAC [LE_SUC_LT; LT_SUC_LE];
|miz}));;

let LT_SUC = Miz3_inline.prove
 (`!m n. (SUC m < SUC n) <=> (m < n)`,
  ("@binding:arith.ml:314:4:LT_SUC:0", {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) < (SUC:num->num) (n:num)) =
    ((m:num) < (n:num)) [1] by REWRITE_TAC [LT_SUC_LE; LE_SUC_LT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Base cases.                                                               *)
(* ------------------------------------------------------------------------- *)

let LE_0 = Miz3_inline.prove
 (`!n. 0 <= n`,
  ("@binding:arith.ml:322:4:LE_0:0", {miz|!(n:num). 0 <= (n:num) [1]
proof
  0 <= 0 [2] by ASM_REWRITE_TAC [LE];
  !(n:num). 0 <= (n:num) ==> 0 <= (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume 0 <= (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_0 = Miz3_inline.prove
 (`!n. 0 < SUC n`,
  ("@binding:arith.ml:326:4:LT_0:0", {miz|!(n:num). 0 < (SUC:num->num) (n:num) [1] by REWRITE_TAC [LT_SUC_LE; LE_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexivity.                                                              *)
(* ------------------------------------------------------------------------- *)

let LE_REFL = Miz3_inline.prove
 (`!n. n <= n`,
  ("@binding:arith.ml:334:4:LE_REFL:0", {miz|!(n:num). (n:num) <= (n:num) [1]
proof
  0 <= 0 [2] by REWRITE_TAC [LE];
  !(n:num).
      (n:num) <= (n:num)
      ==> (SUC:num->num) (n:num) <= (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (n:num) <= (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_REFL = Miz3_inline.prove
 (`!n. ~(n < n)`,
  ("@binding:arith.ml:338:4:LT_REFL:0", {miz|!(n:num). ~((n:num) < (n:num)) [1]
proof
  ~(0 < 0) [2] by REWRITE_TAC [LT];
  !(n:num).
      ~((n:num) < (n:num))
      ==> ~((SUC:num->num) (n:num) < (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume ~((n:num) < (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LT_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_IMP_NE = Miz3_inline.prove
 (`!m n:num. m < n ==> ~(m = n)`,
  ("@binding:arith.ml:342:4:LT_IMP_NE:0", {miz|!(m:num) (n:num). (m:num) < (n:num) ==> ~((m:num) = (n:num)) [1] by MESON_TAC [LT_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Antisymmetry.                                                             *)
(* ------------------------------------------------------------------------- *)

let LE_ANTISYM = Miz3_inline.prove
 (`!m n. (m <= n /\ n <= m) <=> (m = n)`,
  ("@binding:arith.ml:350:4:LE_ANTISYM:0", {miz|!(m:num) (n:num).
    ((m:num) <= (n:num) /\ (n:num) <= (m:num)) = (m:num) = (n:num) [1]
proof
  0 <= 0 [2] by REWRITE_TAC [LE; NOT_SUC; GSYM NOT_SUC];
  (0 <= 0 /\ 0 <= 0) = 0 = 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [LE_SUC; SUC_INJ]),2;
  !(n:num).
      (0 <= (n:num) /\ (n:num) <= 0) = 0 = (n:num)
      ==> (0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= 0) =
          0 =
          (SUC:num->num) (n:num) [4]
  proof
    let n be num;
    assume (0 <= (n:num) /\ (n:num) <= 0) = 0 = (n:num) [5];
    (0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= 0) =
    0 =
    (SUC:num->num) (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; NOT_SUC; GSYM NOT_SUC]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; SUC_INJ]),5,6;
  !(m:num).
      (!(n:num).
           ((m:num) <= (n:num) /\ (n:num) <= (m:num)) =
           (m:num) =
           (n:num))
      ==> ((SUC:num->num) (m:num) <= 0 /\ 0 <= (SUC:num->num) (m:num)) =
          (SUC:num->num) (m:num) =
          0 [7]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) <= (n:num) /\ (n:num) <= (m:num)) =
               (m:num) =
               (n:num) [8];
    ((SUC:num->num) (m:num) <= 0 /\ 0 <= (SUC:num->num) (m:num)) =
    (SUC:num->num) (m:num) =
    0 [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; NOT_SUC; GSYM NOT_SUC]),8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; SUC_INJ]),8,9;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) <= (n:num) /\
       (n:num) <= (SUC:num->num) (m:num)) =
      (SUC:num->num) (m:num) =
      (n:num)
      ==> (!(n':num).
               ((m:num) <= (n':num) /\ (n':num) <= (m:num)) =
               (m:num) =
               (n':num))
      ==> ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) <= (SUC:num->num) (m:num)) =
          (SUC:num->num) (m:num) =
          (SUC:num->num) (n:num) [10]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) <= (n:num) /\
            (n:num) <= (SUC:num->num) (m:num)) =
           (SUC:num->num) (m:num) =
           (n:num) [11];
    assume !(n:num).
               ((m:num) <= (n:num) /\ (n:num) <= (m:num)) =
               (m:num) =
               (n:num) [12];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; SUC_INJ]),12,11;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),3,4,7,10;
|miz}));;

let LT_ANTISYM = Miz3_inline.prove
 (`!m n. ~(m < n /\ n < m)`,
  ("@binding:arith.ml:355:4:LT_ANTISYM:0", {miz|!(m:num) (n:num). ~((m:num) < (n:num) /\ (n:num) < (m:num)) [1]
proof
  ~(0 < 0) [2] by REWRITE_TAC [LT];
  ~(0 < 0 /\ 0 < 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [LT_SUC]),2;
  !(n:num).
      ~(0 < (n:num) /\ (n:num) < 0)
      ==> ~(0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0) [4]
  proof
    let n be num;
    assume ~(0 < (n:num) /\ (n:num) < 0) [5];
    ~(0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC]),5,6;
  !(m:num).
      (!(n:num). ~((m:num) < (n:num) /\ (n:num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) < 0 /\ 0 < (SUC:num->num) (m:num)) [7]
  proof
    let m be num;
    assume !(n:num). ~((m:num) < (n:num) /\ (n:num) < (m:num)) [8];
    ~((SUC:num->num) (m:num) < 0 /\ 0 < (SUC:num->num) (m:num)) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT]),8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC]),8,9;
  !(n:num) (m:num).
      ~((SUC:num->num) (m:num) < (n:num) /\
        (n:num) < (SUC:num->num) (m:num))
      ==> (!(n':num). ~((m:num) < (n':num) /\ (n':num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
            (SUC:num->num) (n:num) < (SUC:num->num) (m:num)) [10]
  proof
    let n m be num;
    assume ~((SUC:num->num) (m:num) < (n:num) /\
             (n:num) < (SUC:num->num) (m:num)) [11];
    assume !(n:num). ~((m:num) < (n:num) /\ (n:num) < (m:num)) [12];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT_SUC]),12,11;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),3,4,7,10;
|miz}));;

let LET_ANTISYM = Miz3_inline.prove
 (`!m n. ~(m <= n /\ n < m)`,
  ("@binding:arith.ml:359:4:LET_ANTISYM:0", {miz|!(m:num) (n:num). ~((m:num) <= (n:num) /\ (n:num) < (m:num)) [1]
proof
  ~(0 <= 0 /\ 0 < 0) [2] by REWRITE_TAC [LE; LT; NOT_SUC];
  !(n:num).
      ~(0 <= (n:num) /\ (n:num) < 0)
      ==> ~(0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0) [3]
  proof
    let n be num;
    assume ~(0 <= (n:num) /\ (n:num) < 0) [4];
    ~(0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LT; NOT_SUC]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),4,5;
  !(m:num).
      (!(n:num). ~((m:num) <= (n:num) /\ (n:num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) <= 0 /\ 0 < (SUC:num->num) (m:num)) [6]
  proof
    let m be num;
    assume !(n:num). ~((m:num) <= (n:num) /\ (n:num) < (m:num)) [7];
    ~((SUC:num->num) (m:num) <= 0 /\ 0 < (SUC:num->num) (m:num)) [8]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LT; NOT_SUC]),7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),7,8;
  !(n:num) (m:num).
      ~((SUC:num->num) (m:num) <= (n:num) /\
        (n:num) < (SUC:num->num) (m:num))
      ==> (!(n':num). ~((m:num) <= (n':num) /\ (n':num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
            (SUC:num->num) (n:num) < (SUC:num->num) (m:num)) [9]
  proof
    let n m be num;
    assume ~((SUC:num->num) (m:num) <= (n:num) /\
             (n:num) < (SUC:num->num) (m:num)) [10];
    assume !(n:num). ~((m:num) <= (n:num) /\ (n:num) < (m:num)) [11];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),11,10;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,6,9;
|miz}));;

let LTE_ANTISYM = Miz3_inline.prove
 (`!m n. ~(m < n /\ n <= m)`,
  ("@binding:arith.ml:364:4:LTE_ANTISYM:0", {miz|!(m:num) (n:num). ~((m:num) < (n:num) /\ (n:num) <= (m:num)) [1]
proof
  !(m:num) (n:num). ~((n:num) <= (m:num) /\ (m:num) < (n:num)) [2]
    by REWRITE_TAC [LET_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transitivity.                                                             *)
(* ------------------------------------------------------------------------- *)

let LE_TRANS = Miz3_inline.prove
 (`!m n p. m <= n /\ n <= p ==> m <= p`,
  ("@binding:arith.ml:372:4:LE_TRANS:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) /\ (n:num) <= (p:num) ==> (m:num) <= (p:num) [1]
proof
  0 <= 0 /\ 0 <= 0 ==> 0 <= 0 [2] by ASM_REWRITE_TAC [LE_SUC; LE_0];
  !(p:num).
      (0 <= 0 /\ 0 <= (p:num) ==> 0 <= (p:num))
      ==> 0 <= 0 /\ 0 <= (SUC:num->num) (p:num)
      ==> 0 <= (SUC:num->num) (p:num) [3]
  proof
    let p be num;
    assume 0 <= 0 /\ 0 <= (p:num) ==> 0 <= (p:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LE_0]),4;
  !(n:num).
      (!(p:num). 0 <= (n:num) /\ (n:num) <= (p:num) ==> 0 <= (p:num))
      ==> 0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= 0
      ==> 0 <= 0 [5]
  proof
    let n be num;
    assume !(p:num).
               0 <= (n:num) /\ (n:num) <= (p:num) ==> 0 <= (p:num) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LE_0]),6;
  !(n:num) (p:num).
      (0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= (p:num)
       ==> 0 <= (p:num))
      ==> (!(p':num).
               0 <= (n:num) /\ (n:num) <= (p':num) ==> 0 <= (p':num))
      ==> 0 <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)
      ==> 0 <= (SUC:num->num) (p:num) [7]
  proof
    let n p be num;
    assume 0 <= (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) <= (p:num)
           ==> 0 <= (p:num) [8];
    assume !(p:num).
               0 <= (n:num) /\ (n:num) <= (p:num) ==> 0 <= (p:num) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LE_0]),9,8;
  !(m:num).
      (!(n:num) (p:num).
           (m:num) <= (n:num) /\ (n:num) <= (p:num)
           ==> (m:num) <= (p:num))
      ==> (SUC:num->num) (m:num) <= 0 /\ 0 <= 0
      ==> (SUC:num->num) (m:num) <= 0 [10]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num) [11];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LE_0]),11;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) <= 0 /\ 0 <= (p:num)
       ==> (SUC:num->num) (m:num) <= (p:num))
      ==> (!(n:num) (p':num).
               (m:num) <= (n:num) /\ (n:num) <= (p':num)
               ==> (m:num) <= (p':num))
      ==> (SUC:num->num) (m:num) <= 0 /\ 0 <= (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (p:num) [12]
  proof
    let m p be num;
    assume (SUC:num->num) (m:num) <= 0 /\ 0 <= (p:num)
           ==> (SUC:num->num) (m:num) <= (p:num) [13];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num) [14];
    (SUC:num->num) (m:num) <= 0 ==> (m:num) <= (p:num) [15]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LE; NOT_SUC]),14,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LE_0]),14,13,15;
  !(n:num) (m:num).
      (!(p:num).
           (SUC:num->num) (m:num) <= (n:num) /\ (n:num) <= (p:num)
           ==> (SUC:num->num) (m:num) <= (p:num))
      ==> (!(n':num) (p:num).
               (m:num) <= (n':num) /\ (n':num) <= (p:num)
               ==> (m:num) <= (p:num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= 0
      ==> (SUC:num->num) (m:num) <= 0 [16]
  proof
    let n m be num;
    assume !(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) <= (p:num) [17];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num) [18];
    (m:num) <= (n:num) /\ (SUC:num->num) (n:num) <= 0
    ==> (SUC:num->num) (m:num) <= 0 [19]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LE; NOT_SUC]),18,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LE_0]),18,17,19;
  !(n:num) (m:num) (p:num).
      ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
       (SUC:num->num) (n:num) <= (p:num)
       ==> (SUC:num->num) (m:num) <= (p:num))
      ==> (!(p':num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) <= (p':num)
               ==> (SUC:num->num) (m:num) <= (p':num))
      ==> (!(n':num) (p':num).
               (m:num) <= (n':num) /\ (n':num) <= (p':num)
               ==> (m:num) <= (p':num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (p:num) [20]
  proof
    let n m p be num;
    assume (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) <= (p:num)
           ==> (SUC:num->num) (m:num) <= (p:num) [21];
    assume !(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) <= (p:num) [22];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num) [23];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_SUC; LE_0]),23,22,21;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,7,10,12,16,20;
|miz}));;

let LT_TRANS = Miz3_inline.prove
 (`!m n p. m < n /\ n < p ==> m < p`,
  ("@binding:arith.ml:377:4:LT_TRANS:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) < (n:num) /\ (n:num) < (p:num) ==> (m:num) < (p:num) [1]
proof
  0 < 0 /\ 0 < 0 ==> 0 < 0 [2] by ASM_REWRITE_TAC [LT_SUC; LT_0];
  !(p:num).
      (0 < 0 /\ 0 < (p:num) ==> 0 < (p:num))
      ==> 0 < 0 /\ 0 < (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [3]
  proof
    let p be num;
    assume 0 < 0 /\ 0 < (p:num) ==> 0 < (p:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LT_SUC; LT_0]),4;
  !(n:num).
      (!(p:num). 0 < (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num))
      ==> 0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0
      ==> 0 < 0 [5]
  proof
    let n be num;
    assume !(p:num). 0 < (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num) [6];
    (SUC:num->num) (n:num) < 0 ==> 0 < 0 [7]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; NOT_SUC]),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC; LT_0]),6,7;
  !(n:num) (p:num).
      (0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < (p:num)
       ==> 0 < (p:num))
      ==> (!(p':num).
               0 < (n:num) /\ (n:num) < (p':num) ==> 0 < (p':num))
      ==> 0 < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [8]
  proof
    let n p be num;
    assume 0 < (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) < (p:num)
           ==> 0 < (p:num) [9];
    assume !(p:num). 0 < (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT_SUC; LT_0]),10,9;
  !(m:num).
      (!(n:num) (p:num).
           (m:num) < (n:num) /\ (n:num) < (p:num) ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) < 0 /\ 0 < 0
      ==> (SUC:num->num) (m:num) < 0 [11]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [12];
    (SUC:num->num) (m:num) < 0 /\ 0 < 0 ==> (SUC:num->num) (m:num) < 0 [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; NOT_SUC]),12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC; LT_0]),12,13;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) < 0 /\ 0 < (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p':num).
               (m:num) < (n:num) /\ (n:num) < (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) < 0 /\ 0 < (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [14]
  proof
    let m p be num;
    assume (SUC:num->num) (m:num) < 0 /\ 0 < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [15];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [16];
    (SUC:num->num) (m:num) < 0 ==> (m:num) < (p:num) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; NOT_SUC]),16,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LT_SUC; LT_0]),16,15,17;
  !(n:num) (m:num).
      (!(p:num).
           (SUC:num->num) (m:num) < (n:num) /\ (n:num) < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n':num) (p:num).
               (m:num) < (n':num) /\ (n':num) < (p:num)
               ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < 0
      ==> (SUC:num->num) (m:num) < 0 [18]
  proof
    let n m be num;
    assume !(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [19];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [20];
    (m:num) < (n:num) /\ (SUC:num->num) (n:num) < 0
    ==> (SUC:num->num) (m:num) < 0 [21]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; NOT_SUC]),20,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LT_SUC; LT_0]),20,19,21;
  !(n:num) (m:num) (p:num).
      ((SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
       (SUC:num->num) (n:num) < (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(p':num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) < (p':num)
               ==> (SUC:num->num) (m:num) < (p':num))
      ==> (!(n':num) (p':num).
               (m:num) < (n':num) /\ (n':num) < (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [22]
  proof
    let n m p be num;
    assume (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [23];
    assume !(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [24];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [25];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LT_SUC; LT_0]),25,24,23;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,8,11,14,18,22;
|miz}));;

let LET_TRANS = Miz3_inline.prove
 (`!m n p. m <= n /\ n < p ==> m < p`,
  ("@binding:arith.ml:382:4:LET_TRANS:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) /\ (n:num) < (p:num) ==> (m:num) < (p:num) [1]
proof
  0 <= 0 /\ 0 < 0 ==> 0 < 0 [2] by REWRITE_TAC [LT; LE; NOT_SUC];
  !(p:num).
      (0 <= 0 /\ 0 < (p:num) ==> 0 < (p:num))
      ==> 0 <= 0 /\ 0 < (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [3]
  proof
    let p be num;
    assume 0 <= 0 /\ 0 < (p:num) ==> 0 < (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),4;
  !(n:num).
      (!(p:num). 0 <= (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num))
      ==> 0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0
      ==> 0 < 0 [5]
  proof
    let n be num;
    assume !(p:num). 0 <= (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num) [6];
    0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < 0 ==> 0 < 0 [7]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; LE; NOT_SUC]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),6,7;
  !(n:num) (p:num).
      (0 <= (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) < (p:num)
       ==> 0 < (p:num))
      ==> (!(p':num).
               0 <= (n:num) /\ (n:num) < (p':num) ==> 0 < (p':num))
      ==> 0 <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [8]
  proof
    let n p be num;
    assume 0 <= (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) < (p:num)
           ==> 0 < (p:num) [9];
    assume !(p:num). 0 <= (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),10,9;
  !(m:num).
      (!(n:num) (p:num).
           (m:num) <= (n:num) /\ (n:num) < (p:num)
           ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) <= 0 /\ 0 < 0
      ==> (SUC:num->num) (m:num) < 0 [11]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [12];
    (SUC:num->num) (m:num) <= 0 /\ 0 < 0 ==> (SUC:num->num) (m:num) < 0 [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; LE; NOT_SUC]),12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),12,13;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) <= 0 /\ 0 < (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p':num).
               (m:num) <= (n:num) /\ (n:num) < (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) <= 0 /\ 0 < (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [14]
  proof
    let m p be num;
    assume (SUC:num->num) (m:num) <= 0 /\ 0 < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [15];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [16];
    (SUC:num->num) (m:num) <= 0 ==> (m:num) < (p:num) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; LE; NOT_SUC]),16,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),16,15,17;
  !(n:num) (m:num).
      (!(p:num).
           (SUC:num->num) (m:num) <= (n:num) /\ (n:num) < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n':num) (p:num).
               (m:num) <= (n':num) /\ (n':num) < (p:num)
               ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < 0
      ==> (SUC:num->num) (m:num) < 0 [18]
  proof
    let n m be num;
    assume !(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [19];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [20];
    (m:num) <= (n:num) /\ (SUC:num->num) (n:num) < 0
    ==> (SUC:num->num) (m:num) < 0 [21]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; LE; NOT_SUC]),20,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),20,19,21;
  !(n:num) (m:num) (p:num).
      ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
       (SUC:num->num) (n:num) < (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(p':num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) < (p':num)
               ==> (SUC:num->num) (m:num) < (p':num))
      ==> (!(n':num) (p':num).
               (m:num) <= (n':num) /\ (n':num) < (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) < (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [22]
  proof
    let n m p be num;
    assume (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) < (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [23];
    assume !(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [24];
    assume !(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num) [25];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),25,24,23;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,8,11,14,18,22;
|miz}));;

let LTE_TRANS = Miz3_inline.prove
 (`!m n p. m < n /\ n <= p ==> m < p`,
  ("@binding:arith.ml:387:4:LTE_TRANS:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) < (n:num) /\ (n:num) <= (p:num) ==> (m:num) < (p:num) [1]
proof
  0 < 0 /\ 0 <= 0 ==> 0 < 0 [2] by REWRITE_TAC [LT; LE; NOT_SUC];
  !(p:num).
      (0 < 0 /\ 0 <= (p:num) ==> 0 < (p:num))
      ==> 0 < 0 /\ 0 <= (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [3]
  proof
    let p be num;
    assume 0 < 0 /\ 0 <= (p:num) ==> 0 < (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),4;
  !(n:num).
      (!(p:num). 0 < (n:num) /\ (n:num) <= (p:num) ==> 0 < (p:num))
      ==> 0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= 0
      ==> 0 < 0 [5]
  proof
    let n be num;
    assume !(p:num). 0 < (n:num) /\ (n:num) <= (p:num) ==> 0 < (p:num) [6];
    (SUC:num->num) (n:num) <= 0 ==> 0 < 0 [7]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; LE; NOT_SUC]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),6,7;
  !(n:num) (p:num).
      (0 < (SUC:num->num) (n:num) /\ (SUC:num->num) (n:num) <= (p:num)
       ==> 0 < (p:num))
      ==> (!(p':num).
               0 < (n:num) /\ (n:num) <= (p':num) ==> 0 < (p':num))
      ==> 0 < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)
      ==> 0 < (SUC:num->num) (p:num) [8]
  proof
    let n p be num;
    assume 0 < (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) <= (p:num)
           ==> 0 < (p:num) [9];
    assume !(p:num). 0 < (n:num) /\ (n:num) <= (p:num) ==> 0 < (p:num) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),10,9;
  !(m:num).
      (!(n:num) (p:num).
           (m:num) < (n:num) /\ (n:num) <= (p:num)
           ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) < 0 /\ 0 <= 0
      ==> (SUC:num->num) (m:num) < 0 [11]
  proof
    let m be num;
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num) [12];
    (SUC:num->num) (m:num) < 0 /\ 0 <= 0 ==> (SUC:num->num) (m:num) < 0 [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT; LE; NOT_SUC]),12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),12,13;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) < 0 /\ 0 <= (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p':num).
               (m:num) < (n:num) /\ (n:num) <= (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) < 0 /\ 0 <= (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [14]
  proof
    let m p be num;
    assume (SUC:num->num) (m:num) < 0 /\ 0 <= (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [15];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num) [16];
    (SUC:num->num) (m:num) < 0 /\ 0 <= (SUC:num->num) (p:num)
    ==> (m:num) < (p:num) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; LE; NOT_SUC]),16,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),16,15,17;
  !(n:num) (m:num).
      (!(p:num).
           (SUC:num->num) (m:num) < (n:num) /\ (n:num) <= (p:num)
           ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n':num) (p:num).
               (m:num) < (n':num) /\ (n':num) <= (p:num)
               ==> (m:num) < (p:num))
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= 0
      ==> (SUC:num->num) (m:num) < 0 [18]
  proof
    let n m be num;
    assume !(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [19];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num) [20];
    (m:num) < (n:num) /\ (SUC:num->num) (n:num) <= 0
    ==> (SUC:num->num) (m:num) < 0 [21]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; LE; NOT_SUC]),20,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),20,19,21;
  !(n:num) (m:num) (p:num).
      ((SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
       (SUC:num->num) (n:num) <= (p:num)
       ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(p':num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) <= (p':num)
               ==> (SUC:num->num) (m:num) < (p':num))
      ==> (!(n':num) (p':num).
               (m:num) < (n':num) /\ (n':num) <= (p':num)
               ==> (m:num) < (p':num))
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
          (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (p:num) [22]
  proof
    let n m p be num;
    assume (SUC:num->num) (m:num) < (SUC:num->num) (n:num) /\
           (SUC:num->num) (n:num) <= (p:num)
           ==> (SUC:num->num) (m:num) < (p:num) [23];
    assume !(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) < (p:num) [24];
    assume !(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num) [25];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; LT_0]),25,24,23;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,8,11,14,18,22;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Totality.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LE_CASES = Miz3_inline.prove
 (`!m n. m <= n \/ n <= m`,
  ("@binding:arith.ml:396:4:LE_CASES:0", {miz|!(m:num) (n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num) [1]
proof
  0 <= 0 \/ 0 <= 0 [2] by ASM_REWRITE_TAC [LE_0; LE_SUC];
  !(n:num).
      0 <= (n:num) \/ (n:num) <= 0
      ==> 0 <= (SUC:num->num) (n:num) \/ (SUC:num->num) (n:num) <= 0 [3]
  proof
    let n be num;
    assume 0 <= (n:num) \/ (n:num) <= 0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_0; LE_SUC]),4;
  !(m:num).
      (!(n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num))
      ==> (SUC:num->num) (m:num) <= 0 \/ 0 <= (SUC:num->num) (m:num) [5]
  proof
    let m be num;
    assume !(n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_0; LE_SUC]),6;
  !(n:num) (m:num).
      (SUC:num->num) (m:num) <= (n:num) \/
      (n:num) <= (SUC:num->num) (m:num)
      ==> (!(n':num). (m:num) <= (n':num) \/ (n':num) <= (m:num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) \/
          (SUC:num->num) (n:num) <= (SUC:num->num) (m:num) [7]
  proof
    let n m be num;
    assume (SUC:num->num) (m:num) <= (n:num) \/
           (n:num) <= (SUC:num->num) (m:num) [8];
    assume !(n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_0; LE_SUC]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let LT_CASES = Miz3_inline.prove
 (`!m n. (m < n) \/ (n < m) \/ (m = n)`,
  ("@binding:arith.ml:400:4:LT_CASES:0", {miz|!(m:num) (n:num).
    (m:num) < (n:num) \/ (n:num) < (m:num) \/ (m:num) = (n:num) [1]
proof
  0 < 0 \/ 0 < 0 \/ 0 = 0 [2] by ASM_REWRITE_TAC [LT_SUC; SUC_INJ];
  !(n:num).
      0 < (n:num) \/ (n:num) < 0 \/ 0 = (n:num)
      ==> 0 < (SUC:num->num) (n:num) \/
          (SUC:num->num) (n:num) < 0 \/
          0 = (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume 0 < (n:num) \/ (n:num) < 0 \/ 0 = (n:num) [4];
    0 = 0 \/ 0 < 0 [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_0]),4;
    !(n':num).
        0 = (n':num) \/ 0 < (n':num)
        ==> 0 = (SUC:num->num) (n':num) \/ 0 < (SUC:num->num) (n':num) [6]
    proof
      let n' be num;
      assume 0 = (n':num) \/ 0 < (n':num) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT_0]),4,7;
    !(n:num). 0 = (n:num) \/ 0 < (n:num) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    0 = (n:num) \/ 0 < (n:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (W ((o) ((o) ((o) (W (curry SPEC_TAC)) hd) frees) snd)),4,8;
    0 < (SUC:num->num) (n:num) \/
    (SUC:num->num) (n:num) < 0 \/
    0 = (SUC:num->num) (n:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT; NOT_SUC; GSYM NOT_SUC]),4,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC; SUC_INJ]),4,10;
  !(m:num).
      (!(n:num).
           (m:num) < (n:num) \/ (n:num) < (m:num) \/ (m:num) = (n:num))
      ==> (SUC:num->num) (m:num) < 0 \/
          0 < (SUC:num->num) (m:num) \/
          (SUC:num->num) (m:num) = 0 [11]
  proof
    let m be num;
    assume !(n:num).
               (m:num) < (n:num) \/
               (n:num) < (m:num) \/
               (m:num) = (n:num) [12];
    0 = 0 \/ 0 < 0 [13] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_0]),12;
    !(m':num).
        0 = (m':num) \/ 0 < (m':num)
        ==> 0 = (SUC:num->num) (m':num) \/ 0 < (SUC:num->num) (m':num) [14]
    proof
      let m' be num;
      assume 0 = (m':num) \/ 0 < (m':num) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT_0]),12,15;
    !(m:num). 0 = (m:num) \/ 0 < (m:num) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),12,13,14;
    0 = (m:num) \/ 0 < (m:num) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (W ((o) ((o) ((o) (W (curry SPEC_TAC)) hd) frees) snd)),12,16;
    (SUC:num->num) (m:num) < 0 \/
    0 < (SUC:num->num) (m:num) \/
    (SUC:num->num) (m:num) = 0 [18]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT; NOT_SUC; GSYM NOT_SUC]),12,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LT_SUC; SUC_INJ]),12,18;
  !(m:num) (n:num).
      (SUC:num->num) (m:num) < (n:num) \/
      (n:num) < (SUC:num->num) (m:num) \/
      (SUC:num->num) (m:num) = (n:num)
      ==> (!(n':num).
               (m:num) < (n':num) \/
               (n':num) < (m:num) \/
               (m:num) = (n':num))
      ==> (SUC:num->num) (m:num) < (SUC:num->num) (n:num) \/
          (SUC:num->num) (n:num) < (SUC:num->num) (m:num) \/
          (SUC:num->num) (m:num) = (SUC:num->num) (n:num) [19]
  proof
    let m n be num;
    assume (SUC:num->num) (m:num) < (n:num) \/
           (n:num) < (SUC:num->num) (m:num) \/
           (SUC:num->num) (m:num) = (n:num) [20];
    assume !(n:num).
               (m:num) < (n:num) \/
               (n:num) < (m:num) \/
               (m:num) = (n:num) [21];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT_SUC; SUC_INJ]),21,20;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,11,19;
|miz}));;

let LET_CASES = Miz3_inline.prove
 (`!m n. m <= n \/ n < m`,
  ("@binding:arith.ml:407:4:LET_CASES:0", {miz|!(m:num) (n:num). (m:num) <= (n:num) \/ (n:num) < (m:num) [1]
proof
  0 <= 0 \/ 0 < 0 [2] by ASM_REWRITE_TAC [LE_SUC_LT; LT_SUC_LE; LE_0];
  !(n:num).
      0 <= (n:num) \/ (n:num) < 0
      ==> 0 <= (SUC:num->num) (n:num) \/ (SUC:num->num) (n:num) < 0 [3]
  proof
    let n be num;
    assume 0 <= (n:num) \/ (n:num) < 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC_LT; LT_SUC_LE; LE_0]),4;
  !(m:num).
      (!(n:num). (m:num) <= (n:num) \/ (n:num) < (m:num))
      ==> (SUC:num->num) (m:num) <= 0 \/ 0 < (SUC:num->num) (m:num) [5]
  proof
    let m be num;
    assume !(n:num). (m:num) <= (n:num) \/ (n:num) < (m:num) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC_LT; LT_SUC_LE; LE_0]),6;
  !(n:num) (m:num).
      (SUC:num->num) (m:num) <= (n:num) \/
      (n:num) < (SUC:num->num) (m:num)
      ==> (!(n':num). (m:num) <= (n':num) \/ (n':num) < (m:num))
      ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num) \/
          (SUC:num->num) (n:num) < (SUC:num->num) (m:num) [7]
  proof
    let n m be num;
    assume (SUC:num->num) (m:num) <= (n:num) \/
           (n:num) < (SUC:num->num) (m:num) [8];
    assume !(n:num). (m:num) <= (n:num) \/ (n:num) < (m:num) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC_LT; LT_SUC_LE; LE_0]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let LTE_CASES = Miz3_inline.prove
 (`!m n. m < n \/ n <= m`,
  ("@binding:arith.ml:411:4:LTE_CASES:0", {miz|!(m:num) (n:num). (m:num) < (n:num) \/ (n:num) <= (m:num) [1]
proof
  !(m:num) (n:num). (n:num) <= (m:num) \/ (m:num) < (n:num) [2]
    by MATCH_ACCEPT_TAC LET_CASES;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [DISJ_SYM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relationship between orderings.                                           *)
(* ------------------------------------------------------------------------- *)

let LE_LT = Miz3_inline.prove
 (`!m n. (m <= n) <=> (m < n) \/ (m = n)`,
  ("@binding:arith.ml:419:4:LE_LT:0", {miz|!(m:num) (n:num).
    ((m:num) <= (n:num)) = ((m:num) < (n:num) \/ (m:num) = (n:num)) [1]
proof
  (0 <= 0) = (0 < 0 \/ 0 = 0) [2]
    by ASM_REWRITE_TAC [LE_SUC; LT_SUC; SUC_INJ; LE_0; LT_0];
  !(n:num).
      (0 <= (n:num)) = (0 < (n:num) \/ 0 = (n:num))
      ==> (0 <= (SUC:num->num) (n:num)) =
          (0 < (SUC:num->num) (n:num) \/ 0 = (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (0 <= (n:num)) = (0 < (n:num) \/ 0 = (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; SUC_INJ; LE_0; LT_0]),4;
  !(m:num).
      (!(n:num).
           ((m:num) <= (n:num)) =
           ((m:num) < (n:num) \/ (m:num) = (n:num)))
      ==> ((SUC:num->num) (m:num) <= 0) =
          ((SUC:num->num) (m:num) < 0 \/ (SUC:num->num) (m:num) = 0) [5]
  proof
    let m be num;
    assume !(n:num).
               ((m:num) <= (n:num)) =
               ((m:num) < (n:num) \/ (m:num) = (n:num)) [6];
    ((SUC:num->num) (m:num) <= 0) =
    ((SUC:num->num) (m:num) < 0 \/ (SUC:num->num) (m:num) = 0) [7]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LT]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC; SUC_INJ; LE_0; LT_0]),6,7;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) <= (n:num)) =
      ((SUC:num->num) (m:num) < (n:num) \/
       (SUC:num->num) (m:num) = (n:num))
      ==> (!(n':num).
               ((m:num) <= (n':num)) =
               ((m:num) < (n':num) \/ (m:num) = (n':num)))
      ==> ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) =
          ((SUC:num->num) (m:num) < (SUC:num->num) (n:num) \/
           (SUC:num->num) (m:num) = (SUC:num->num) (n:num)) [8]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) <= (n:num)) =
           ((SUC:num->num) (m:num) < (n:num) \/
            (SUC:num->num) (m:num) = (n:num)) [9];
    assume !(n:num).
               ((m:num) <= (n:num)) =
               ((m:num) < (n:num) \/ (m:num) = (n:num)) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC; SUC_INJ; LE_0; LT_0]),10,9;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,8;
|miz}));;

let LT_LE = Miz3_inline.prove
 (`!m n. (m < n) <=> (m <= n) /\ ~(m = n)`,
  ("@binding:arith.ml:425:4:LT_LE:0", {miz|!(m:num) (n:num).
    ((m:num) < (n:num)) = ((m:num) <= (n:num) /\ ~((m:num) = (n:num))) [1]
proof
  !(m:num) (n:num).
      ((m:num) < (n:num)) =
      (((m:num) < (n:num) \/ (m:num) = (n:num)) /\
       ~((m:num) = (n:num))) [2]
  proof
    let m n be num;
    (m:num) < (n:num)
    ==> ((m:num) < (n:num) \/ (m:num) = (n:num)) /\
        ~((m:num) = (n:num)) [3]
    proof
      assume (m:num) < (n:num) [4];
      (n:num) < (n:num) ==> (F:bool) [5]
      proof
        assume (n:num) < (n:num) [6];
        (n:num) < (n:num) ==> (F:bool) [7] by REWRITE_TAC [LT_REFL];
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,7;
      ~((m:num) = (n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST_ALL_TAC),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,8;
    (m:num) = (n:num) ==> ~((m:num) = (n:num)) ==> (m:num) < (n:num) [9]
    proof
      assume (m:num) = (n:num) [10];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),10;
    ((m:num) < (n:num) \/ (m:num) = (n:num)) /\ ~((m:num) = (n:num))
    ==> (m:num) < (n:num) [11]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),9;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_LT]),2;
|miz}));;

let NOT_LE = Miz3_inline.prove
 (`!m n. ~(m <= n) <=> (n < m)`,
  ("@binding:arith.ml:433:4:NOT_LE:0", {miz|!(m:num) (n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)) [1]
proof
  ~(0 <= 0) = (0 < 0) [2]
    by REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0];
  !(n:num).
      ~(0 <= (n:num)) = ((n:num) < 0)
      ==> ~(0 <= (SUC:num->num) (n:num)) = ((SUC:num->num) (n:num) < 0) [3]
  proof
    let n be num;
    assume ~(0 <= (n:num)) = ((n:num) < 0) [4];
    ~(0 <= (SUC:num->num) (n:num)) = ((SUC:num->num) (n:num) < 0) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),4,5;
  !(m:num).
      (!(n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) <= 0) = (0 < (SUC:num->num) (m:num)) [6]
  proof
    let m be num;
    assume !(n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)) [7];
    0 = 0 \/ 0 < 0 [8] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_0]),7;
    !(m':num).
        0 = (m':num) \/ 0 < (m':num)
        ==> 0 = (SUC:num->num) (m':num) \/ 0 < (SUC:num->num) (m':num) [9]
    proof
      let m' be num;
      assume 0 = (m':num) \/ 0 < (m':num) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT_0]),7,10;
    !(m:num). 0 = (m:num) \/ 0 < (m:num) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),7,8,9;
    0 = (m:num) \/ 0 < (m:num) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (W ((o) ((o) ((o) (W (curry SPEC_TAC)) hd) frees) snd)),7,11;
    ~((SUC:num->num) (m:num) <= 0) = (0 < (SUC:num->num) (m:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0]),7,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),7,13;
  !(n:num) (m:num).
      ~((SUC:num->num) (m:num) <= (n:num)) =
      ((n:num) < (SUC:num->num) (m:num))
      ==> (!(n':num). ~((m:num) <= (n':num)) = ((n':num) < (m:num)))
      ==> ~((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) =
          ((SUC:num->num) (n:num) < (SUC:num->num) (m:num)) [14]
  proof
    let n m be num;
    assume ~((SUC:num->num) (m:num) <= (n:num)) =
           ((n:num) < (SUC:num->num) (m:num)) [15];
    assume !(n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)) [16];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),16,15;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,6,14;
|miz}));;

let NOT_LT = Miz3_inline.prove
 (`!m n. ~(m < n) <=> n <= m`,
  ("@binding:arith.ml:440:4:NOT_LT:0", {miz|!(m:num) (n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)) [1]
proof
  ~(0 < 0) = (0 <= 0) [2]
    by REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0];
  !(n:num).
      ~(0 < (n:num)) = ((n:num) <= 0)
      ==> ~(0 < (SUC:num->num) (n:num)) = ((SUC:num->num) (n:num) <= 0) [3]
  proof
    let n be num;
    assume ~(0 < (n:num)) = ((n:num) <= 0) [4];
    0 = 0 \/ 0 < 0 [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_0]),4;
    !(n':num).
        0 = (n':num) \/ 0 < (n':num)
        ==> 0 = (SUC:num->num) (n':num) \/ 0 < (SUC:num->num) (n':num) [6]
    proof
      let n' be num;
      assume 0 = (n':num) \/ 0 < (n':num) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT_0]),4,7;
    !(n:num). 0 = (n:num) \/ 0 < (n:num) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    0 = (n:num) \/ 0 < (n:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (W ((o) ((o) ((o) (W (curry SPEC_TAC)) hd) frees) snd)),4,8;
    ~(0 < (SUC:num->num) (n:num)) = ((SUC:num->num) (n:num) <= 0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0]),4,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),4,10;
  !(m:num).
      (!(n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)))
      ==> ~((SUC:num->num) (m:num) < 0) = (0 <= (SUC:num->num) (m:num)) [11]
  proof
    let m be num;
    assume !(n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)) [12];
    ~((SUC:num->num) (m:num) < 0) = (0 <= (SUC:num->num) (m:num)) [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LT; NOT_SUC; GSYM NOT_SUC; LE_0]),12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),12,13;
  !(n:num) (m:num).
      ~((SUC:num->num) (m:num) < (n:num)) =
      ((n:num) <= (SUC:num->num) (m:num))
      ==> (!(n':num). ~((m:num) < (n':num)) = ((n':num) <= (m:num)))
      ==> ~((SUC:num->num) (m:num) < (SUC:num->num) (n:num)) =
          ((SUC:num->num) (n:num) <= (SUC:num->num) (m:num)) [14]
  proof
    let n m be num;
    assume ~((SUC:num->num) (m:num) < (n:num)) =
           ((n:num) <= (SUC:num->num) (m:num)) [15];
    assume !(n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)) [16];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC; LT_SUC]),16,15;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,11,14;
|miz}));;

let LT_IMP_LE = Miz3_inline.prove
 (`!m n. m < n ==> m <= n`,
  ("@binding:arith.ml:447:4:LT_IMP_LE:0", {miz|!(m:num) (n:num). (m:num) < (n:num) ==> (m:num) <= (n:num) [1]
proof
  !(m:num) (n:num).
      (m:num) <= (n:num) /\ ~((m:num) = (n:num)) ==> (m:num) <= (n:num) [2]
    by REPEAT STRIP_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_LE]),2;
|miz}));;

let EQ_IMP_LE = Miz3_inline.prove
 (`!m n. (m = n) ==> m <= n`,
  ("@binding:arith.ml:451:4:EQ_IMP_LE:0", {miz|!(m:num) (n:num). (m:num) = (n:num) ==> (m:num) <= (n:num) [1]
proof
  let m n be num;
  assume (m:num) = (n:num) [2];
qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Often useful to shuffle between different versions of "0 < n".            *)
(* ------------------------------------------------------------------------- *)

let LT_NZ = Miz3_inline.prove
 (`!n. 0 < n <=> ~(n = 0)`,
  ("@binding:arith.ml:459:4:LT_NZ:0", {miz|!(n:num). (0 < (n:num)) = ~((n:num) = 0) [1]
proof
  (0 < 0) = ~(0 = 0) [2] by ASM_REWRITE_TAC [NOT_SUC; LT; EQ_SYM_EQ];
  !(n:num).
      (0 < (n:num)) = ~((n:num) = 0)
      ==> (0 < (SUC:num->num) (n:num)) = ~((SUC:num->num) (n:num) = 0) [3]
  proof
    let n be num;
    assume (0 < (n:num)) = ~((n:num) = 0) [4];
    (n:num) = 0 \/ ~((n:num) = 0) [5]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_SUC; LT; EQ_SYM_EQ]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LE_1 = Miz3_inline.prove
 (`(!n. ~(n = 0) ==> 0 < n) /\
   (!n. ~(n = 0) ==> 1 <= n) /\
   (!n. 0 < n ==> ~(n = 0)) /\
   (!n. 0 < n ==> 1 <= n) /\
   (!n. 1 <= n ==> 0 < n) /\
   (!n. 1 <= n ==> ~(n = 0))`,
  ("@binding:arith.ml:464:4:LE_1:0", {miz|(!(n:num). ~((n:num) = 0) ==> 0 < (n:num)) /\
(!(n:num). ~((n:num) = 0) ==> 1 <= (n:num)) /\
(!(n:num). 0 < (n:num) ==> ~((n:num) = 0)) /\
(!(n:num). 0 < (n:num) ==> 1 <= (n:num)) /\
(!(n:num). 1 <= (n:num) ==> 0 < (n:num)) /\
(!(n:num). 1 <= (n:num) ==> ~((n:num) = 0)) [1] by REWRITE_TAC [LT_NZ; GSYM NOT_LT; ONE; LT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relate the orderings to arithmetic operations.                            *)
(* ------------------------------------------------------------------------- *)

let LE_EXISTS = Miz3_inline.prove
 (`!m n. (m <= n) <=> (?d. n = m + d)`,
  ("@binding:arith.ml:477:4:LE_EXISTS:0", {miz|!(m:num) (n:num).
    ((m:num) <= (n:num)) = (?(d:num). (n:num) = (m:num) + (d:num)) [1]
proof
  let m be num;
  ((m:num) = 0) = (?(d:num). (m:num) = 0 /\ (d:num) = 0) [2]
    by REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL];
  ((m:num) = 0) = (?(d:num). 0 = (m:num) + (d:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONV_RULE (LAND_CONV SYM_CONV) (SPEC_ALL ADD_EQ_0)]),2;
  ((m:num) <= 0) = (?(d:num). 0 = (m:num) + (d:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [LE]),3;
  !(n:num).
      ((m:num) <= (n:num)) = (?(d:num). (n:num) = (m:num) + (d:num))
      ==> ((m:num) <= (SUC:num->num) (n:num)) =
          (?(d:num). (SUC:num->num) (n:num) = (m:num) + (d:num)) [5]
  proof
    let n be num;
    assume ((m:num) <= (n:num)) =
           (?(d:num). (n:num) = (m:num) + (d:num)) [6];
    (SUC:num->num) (n:num) = (SUC:num->num) (n:num) + 0 [7]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES]),6;
    ?(d:num). (SUC:num->num) (n:num) = (SUC:num->num) (n:num) + (d:num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),6,7;
    !(d:num).
        ?(d':num).
            (SUC:num->num) ((m:num) + (d:num)) = (m:num) + (d':num) [9]
    proof
      let d be num;
      (SUC:num->num) ((m:num) + (d:num)) =
      (m:num) + (SUC:num->num) (d:num) [10]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC d")),6,10;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (?(d:num). (SUC:num->num) (n:num) = (m:num) + (d:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),6,9;
    (m:num) = (SUC:num->num) (n:num) \/
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (?(d:num). (SUC:num->num) (n:num) = (m:num) + (d:num)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)),6,8,11;
    (m:num) = (m:num) \/ (?(d:num). (n:num) = (m:num) + (d:num)) [13]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),6;
    (SUC:num->num) (n:num) = (m:num)
    ==> (m:num) = (SUC:num->num) (n:num) \/
        (?(d:num). (n:num) = (m:num) + (d:num)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),6,13;
    (SUC:num->num) (n:num) = (m:num) + 0
    ==> (m:num) = (SUC:num->num) (n:num) \/
        (?(d:num). (n:num) = (m:num) + (d:num)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),6,14;
    !(d:num).
        ((SUC:num->num) (n:num) = (m:num) + (d:num)
         ==> (m:num) = (SUC:num->num) (n:num) \/
             (?(d':num). (n:num) = (m:num) + (d':num)))
        ==> (SUC:num->num) (n:num) = (m:num) + (SUC:num->num) (d:num)
        ==> (m:num) = (SUC:num->num) (n:num) \/
            (?(d':num). (n:num) = (m:num) + (d':num)) [16]
    proof
      let d be num;
      assume (SUC:num->num) (n:num) = (m:num) + (d:num)
             ==> (m:num) = (SUC:num->num) (n:num) \/
             (?(d':num). (n:num) = (m:num) + (d':num)) [17];
      ?(d':num). (m:num) + (d:num) = (m:num) + (d':num) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EQ_ADD_LCANCEL; GSYM EXISTS_REFL]),6,17;
      (m:num) = (SUC:num->num) ((m:num) + (d:num)) \/
      (?(d':num). (m:num) + (d:num) = (m:num) + (d':num)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),6,17,18;
      (n:num) = (m:num) + (d:num)
      ==> (m:num) = (SUC:num->num) (n:num) \/
          (?(d':num). (n:num) = (m:num) + (d':num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),6,17,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),6,17,20;
    !(d:num).
        (SUC:num->num) (n:num) = (m:num) + (d:num)
        ==> (m:num) = (SUC:num->num) (n:num) \/
            (?(d':num). (n:num) = (m:num) + (d':num)) [21]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),6,15,16;
    (?(d:num). (SUC:num->num) (n:num) = (m:num) + (d:num))
    ==> (m:num) = (SUC:num->num) (n:num) \/
        (?(d:num). (n:num) = (m:num) + (d:num)) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),6,21;
    ((m:num) = (SUC:num->num) (n:num) \/
     (?(d:num). (n:num) = (m:num) + (d:num))) =
    (?(d:num). (SUC:num->num) (n:num) = (m:num) + (d:num)) [23]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,12,22;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE]),6,23;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

let LT_EXISTS = Miz3_inline.prove
 (`!m n. (m < n) <=> (?d. n = m + SUC d)`,
  ("@binding:arith.ml:492:4:LT_EXISTS:0", {miz|!(m:num) (n:num).
    ((m:num) < (n:num)) =
    (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num)) [1]
proof
  let m be num;
  ((m:num) < 0) = (?(d:num). 0 = (m:num) + (SUC:num->num) (d:num)) [2]
    by REWRITE_TAC [LT; ADD_CLAUSES; GSYM NOT_SUC];
  !(n:num).
      ((m:num) < (n:num)) =
      (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))
      ==> ((m:num) < (SUC:num->num) (n:num)) =
          (?(d:num).
               (SUC:num->num) (n:num) =
               (m:num) + (SUC:num->num) (d:num)) [3]
  proof
    let n be num;
    assume ((m:num) < (n:num)) =
           (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num)) [4];
    (n:num) = (n:num) + 0 [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES]),4;
    ?(d:num). (n:num) = (n:num) + (d:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),4,5;
    !(d:num).
        ?(d':num).
            (m:num) + (SUC:num->num) (d:num) = (m:num) + (d':num) [7]
    proof
      let d be num;
      (m:num) + (SUC:num->num) (d:num) =
      (m:num) + (SUC:num->num) (d:num) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC d")),4,8;
    (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))
    ==> (?(d:num). (n:num) = (m:num) + (d:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,7;
    (m:num) = (n:num) \/
    (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))
    ==> (?(d:num). (n:num) = (m:num) + (d:num)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)),4,6,9;
    (m:num) = (m:num) \/
    (?(d:num). (m:num) = (SUC:num->num) ((m:num) + (d:num))) [11]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),4;
    (n:num) = (m:num)
    ==> (m:num) = (n:num) \/
        (?(d:num). (n:num) = (SUC:num->num) ((m:num) + (d:num))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,11;
    (n:num) = (m:num) + 0
    ==> (m:num) = (n:num) \/
        (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),4,12;
    !(d:num).
        ((n:num) = (m:num) + (d:num)
         ==> (m:num) = (n:num) \/
             (?(d':num). (n:num) = (m:num) + (SUC:num->num) (d':num)))
        ==> (n:num) = (m:num) + (SUC:num->num) (d:num)
        ==> (m:num) = (n:num) \/
            (?(d':num). (n:num) = (m:num) + (SUC:num->num) (d':num)) [14]
    proof
      let d be num;
      assume (n:num) = (m:num) + (d:num)
             ==> (m:num) = (n:num) \/
                 (?(d':num).
                      (n:num) = (m:num) + (SUC:num->num) (d':num)) [15];
      ?(d':num).
          (SUC:num->num) ((m:num) + (d:num)) =
          (SUC:num->num) ((m:num) + (d':num)) [16]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUC_INJ; EQ_ADD_LCANCEL; GSYM EXISTS_REFL]),4,15;
      (m:num) = (SUC:num->num) ((m:num) + (d:num)) \/
      (?(d':num).
           (SUC:num->num) ((m:num) + (d:num)) =
           (SUC:num->num) ((m:num) + (d':num))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),4,15,16;
      (n:num) = (SUC:num->num) ((m:num) + (d:num))
      ==> (m:num) = (n:num) \/
          (?(d':num). (n:num) = (SUC:num->num) ((m:num) + (d':num))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; SUC_INJ]),4,15,18;
    !(d:num).
        (n:num) = (m:num) + (d:num)
        ==> (m:num) = (n:num) \/
            (?(d':num). (n:num) = (m:num) + (SUC:num->num) (d':num)) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,13,14;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (m:num) = (n:num) \/
        (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num)) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,19;
    ((m:num) = (n:num) \/
     (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))) =
    (?(d:num). (n:num) = (m:num) + (d:num)) [21]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,10,20;
    ((m:num) = (n:num) \/ (m:num) < (n:num)) =
    (?(d:num).
         (SUC:num->num) (n:num) = (SUC:num->num) ((m:num) + (d:num))) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUC_INJ]),4,21;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT; ADD_CLAUSES; GSYM NOT_SUC]),4,22;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Interaction with addition.                                                *)
(* ------------------------------------------------------------------------- *)

let LE_ADD = Miz3_inline.prove
 (`!m n. m <= m + n`,
  ("@binding:arith.ml:509:4:LE_ADD:0", {miz|!(m:num) (n:num). (m:num) <= (m:num) + (n:num) [1]
proof
  let m be num;
  (m:num) <= (m:num) + 0 [2]
    by ASM_REWRITE_TAC [LE; ADD_CLAUSES; LE_REFL];
  !(n:num).
      (m:num) <= (m:num) + (n:num)
      ==> (m:num) <= (m:num) + (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (m:num) <= (m:num) + (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE; ADD_CLAUSES; LE_REFL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LE_ADDR = Miz3_inline.prove
 (`!m n. n <= m + n`,
  ("@binding:arith.ml:514:4:LE_ADDR:0", {miz|!(m:num) (n:num). (n:num) <= (m:num) + (n:num) [1]
proof
  !(m:num) (n:num). (n:num) <= (n:num) + (m:num) [2]
    by MATCH_ACCEPT_TAC LE_ADD;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let LT_ADD = Miz3_inline.prove
 (`!m n. (m < m + n) <=> (0 < n)`,
  ("@binding:arith.ml:518:4:LT_ADD:0", {miz|!(m:num) (n:num). ((m:num) < (m:num) + (n:num)) = (0 < (n:num)) [1]
proof
  !(n:num). (0 < 0 + (n:num)) = (0 < (n:num)) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; LT_SUC];
  !(m:num).
      (!(n:num). ((m:num) < (m:num) + (n:num)) = (0 < (n:num)))
      ==> (!(n:num).
               ((SUC:num->num) (m:num) <
                (SUC:num->num) (m:num) + (n:num)) =
               (0 < (n:num))) [3]
  proof
    let m be num;
    assume !(n:num). ((m:num) < (m:num) + (n:num)) = (0 < (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; LT_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_ADDR = Miz3_inline.prove
 (`!m n. (n < m + n) <=> (0 < m)`,
  ("@binding:arith.ml:522:4:LT_ADDR:0", {miz|!(m:num) (n:num). ((n:num) < (m:num) + (n:num)) = (0 < (m:num)) [1]
proof
  !(m:num) (n:num). ((n:num) < (n:num) + (m:num)) = (0 < (m:num)) [2]
    by MATCH_ACCEPT_TAC LT_ADD;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let LE_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) <= (m + p) <=> n <= p`,
  ("@binding:arith.ml:526:4:LE_ADD_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (n:num) <= (m:num) + (p:num)) = ((n:num) <= (p:num)) [1] by REWRITE_TAC [LE_EXISTS; GSYM ADD_ASSOC; EQ_ADD_LCANCEL];
|miz}));;

let LE_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) <= (n + p) <=> (m <= n)`,
  ("@binding:arith.ml:530:4:LE_ADD_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (p:num) <= (n:num) + (p:num)) = ((m:num) <= (n:num)) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) + (m:num) <= (p:num) + (n:num)) = ((m:num) <= (n:num)) [2]
    by MATCH_ACCEPT_TAC LE_ADD_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let LT_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) < (m + p) <=> n < p`,
  ("@binding:arith.ml:534:4:LT_ADD_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (n:num) < (m:num) + (p:num)) = ((n:num) < (p:num)) [1] by REWRITE_TAC [LT_EXISTS; GSYM ADD_ASSOC; EQ_ADD_LCANCEL; SUC_INJ];
|miz}));;

let LT_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) < (n + p) <=> (m < n)`,
  ("@binding:arith.ml:538:4:LT_ADD_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (p:num) < (n:num) + (p:num)) = ((m:num) < (n:num)) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) + (m:num) < (p:num) + (n:num)) = ((m:num) < (n:num)) [2]
    by MATCH_ACCEPT_TAC LT_ADD_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let LE_ADD2 = Miz3_inline.prove
 (`!m n p q. m <= p /\ n <= q ==> m + n <= p + q`,
  ("@binding:arith.ml:542:4:LE_ADD2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) <= (p:num) /\ (n:num) <= (q:num)
    ==> (m:num) + (n:num) <= (p:num) + (q:num) [1]
proof
  let m n p q be num;
  !(b:num) (a:num).
      (q:num) = (n:num) + (b:num)
      ==> (p:num) = (m:num) + (a:num)
      ==> (?(d:num). (p:num) + (q:num) = ((m:num) + (n:num)) + (d:num)) [2]
  proof
    let b a be num;
    assume (q:num) = (n:num) + (b:num) [3];
    assume (p:num) = (m:num) + (a:num) [4];
    (p:num) + (q:num) = ((m:num) + (n:num)) + (a:num) + (b:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_AC]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a + b")),4,3,5;
  (?(d:num). (p:num) = (m:num) + (d:num)) /\
  (?(d:num). (q:num) = (n:num) + (d:num))
  ==> (?(d:num). (p:num) + (q:num) = ((m:num) + (n:num)) + (d:num)) [6] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:num"))
     (X_CHOOSE_TAC (parse_term "b:num")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),6;
|miz}));;

let LET_ADD2 = Miz3_inline.prove
 (`!m n p q. m <= p /\ n < q ==> m + n < p + q`,
  ("@binding:arith.ml:549:4:LET_ADD2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) <= (p:num) /\ (n:num) < (q:num)
    ==> (m:num) + (n:num) < (p:num) + (q:num) [1]
proof
  let m n p q be num;
  !(b:num) (a:num).
      (q:num) = (n:num) + (SUC:num->num) (b:num)
      ==> (p:num) = (m:num) + (a:num)
      ==> (?(d:num).
               (p:num) + (q:num) =
               ((m:num) + (n:num)) + (SUC:num->num) (d:num)) [2]
  proof
    let b a be num;
    assume (q:num) = (n:num) + (SUC:num->num) (b:num) [3];
    assume (p:num) = (m:num) + (a:num) [4];
    (p:num) + (q:num) =
    ((m:num) + (n:num)) + (SUC:num->num) ((a:num) + (b:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SUC_INJ; ADD_CLAUSES; ADD_AC]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a + b")),4,3,5;
  (?(d:num). (p:num) = (m:num) + (d:num)) /\
  (?(d:num). (q:num) = (n:num) + (SUC:num->num) (d:num))
  ==> (?(d:num).
           (p:num) + (q:num) =
           ((m:num) + (n:num)) + (SUC:num->num) (d:num)) [6] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:num"))
     (X_CHOOSE_TAC (parse_term "b:num")))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS; LT_EXISTS]),6;
|miz}));;

let LTE_ADD2 = Miz3_inline.prove
 (`!m n p q. m < p /\ n <= q ==> m + n < p + q`,
  ("@binding:arith.ml:556:4:LTE_ADD2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) < (p:num) /\ (n:num) <= (q:num)
    ==> (m:num) + (n:num) < (p:num) + (q:num) [1]
proof
  !(m:num) (n:num) (p:num) (q:num).
      (n:num) <= (q:num) /\ (m:num) < (p:num)
      ==> (n:num) + (m:num) < (q:num) + (p:num) [2]
    by MATCH_ACCEPT_TAC LET_ADD2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM; CONJ_SYM]),2;
|miz}));;

let LT_ADD2 = Miz3_inline.prove
 (`!m n p q. m < p /\ n < q ==> m + n < p + q`,
  ("@binding:arith.ml:561:4:LT_ADD2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) < (p:num) /\ (n:num) < (q:num)
    ==> (m:num) + (n:num) < (p:num) + (q:num) [1]
proof
  !(m:num) (n:num) (p:num) (q:num).
      (n:num) < (q:num)
      ==> (m:num) < (p:num)
      ==> (m:num) + (n:num) < (p:num) + (q:num) [2]
  proof
    let m n p q be num;
    assume (n:num) < (q:num) [3];
    assume (m:num) < (p:num) [4];
    (n:num) <= (q:num) [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LT_IMP_LE),4,3,3;
    (m:num) < (p:num) /\ (n:num) <= (q:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LTE_ADD2),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And multiplication.                                                       *)
(* ------------------------------------------------------------------------- *)

let LT_MULT = Miz3_inline.prove
 (`!m n. (0 < m * n) <=> (0 < m) /\ (0 < n)`,
  ("@binding:arith.ml:571:4:LT_MULT:0", {miz|!(m:num) (n:num).
    (0 < (m:num) * (n:num)) = (0 < (m:num) /\ 0 < (n:num)) [1]
proof
  (0 < 0 * 0) = (0 < 0 /\ 0 < 0) [2]
    by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0];
  !(n:num).
      (0 < 0 * (n:num)) = (0 < 0 /\ 0 < (n:num))
      ==> (0 < 0 * (SUC:num->num) (n:num)) =
          (0 < 0 /\ 0 < (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (0 < 0 * (n:num)) = (0 < 0 /\ 0 < (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0]),4;
  !(m:num).
      (!(n:num).
           (0 < (m:num) * (n:num)) = (0 < (m:num) /\ 0 < (n:num)))
      ==> (0 < (SUC:num->num) (m:num) * 0) =
          (0 < (SUC:num->num) (m:num) /\ 0 < 0) [5]
  proof
    let m be num;
    assume !(n:num).
               (0 < (m:num) * (n:num)) = (0 < (m:num) /\ 0 < (n:num)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0]),6;
  !(m:num) (n:num).
      (0 < (SUC:num->num) (m:num) * (n:num)) =
      (0 < (SUC:num->num) (m:num) /\ 0 < (n:num))
      ==> (!(n':num).
               (0 < (m:num) * (n':num)) = (0 < (m:num) /\ 0 < (n':num)))
      ==> (0 < (SUC:num->num) (m:num) * (SUC:num->num) (n:num)) =
          (0 < (SUC:num->num) (m:num) /\ 0 < (SUC:num->num) (n:num)) [7]
  proof
    let m n be num;
    assume (0 < (SUC:num->num) (m:num) * (n:num)) =
           (0 < (SUC:num->num) (m:num) /\ 0 < (n:num)) [8];
    assume !(n:num).
               (0 < (m:num) * (n:num)) = (0 < (m:num) /\ 0 < (n:num)) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let LE_MULT2 = Miz3_inline.prove
 (`!m n p q. m <= n /\ p <= q ==> m * p <= n * q`,
  ("@binding:arith.ml:575:4:LE_MULT2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) <= (n:num) /\ (p:num) <= (q:num)
    ==> (m:num) * (p:num) <= (n:num) * (q:num) [1]
proof
  !(m:num) (p:num) (n:num) (q:num).
      (m:num) <= (n:num) /\ (p:num) <= (q:num)
      ==> (m:num) * (p:num) <= (n:num) * (q:num) [2]
  proof
    let m p n q be num;
    !(b:num) (a:num).
        (q:num) = (p:num) + (b:num)
        ==> (n:num) = (m:num) + (a:num)
        ==> (?(d:num). (n:num) * (q:num) = (m:num) * (p:num) + (d:num)) [3]
    proof
      let b a be num;
      assume (q:num) = (p:num) + (b:num) [4];
      assume (n:num) = (m:num) + (a:num) [5];
      ((m:num) + (a:num)) * (p:num) + ((m:num) + (a:num)) * (b:num) =
      (m:num) * (p:num) +
      (a:num) * (p:num) +
      (m:num) * (b:num) +
      (a:num) * (b:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; ADD_ASSOC]),5,4;
      (n:num) * (q:num) =
      (m:num) * (p:num) +
      (a:num) * (p:num) +
      (m:num) * (b:num) +
      (a:num) * (b:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEFT_ADD_DISTRIB]),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a * p + m * b + a * b")),5,4,7;
    (?(d:num). (n:num) = (m:num) + (d:num)) /\
    (?(d:num). (q:num) = (p:num) + (d:num))
    ==> (?(d:num). (n:num) * (q:num) = (m:num) * (p:num) + (d:num)) [8] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:num"))
     (X_CHOOSE_TAC (parse_term "b:num")))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LT_LMULT = Miz3_inline.prove
 (`!m n p. ~(m = 0) /\ n < p ==> m * n < m * p`,
  ("@binding:arith.ml:584:4:LT_LMULT:0", {miz|!(m:num) (n:num) (p:num).
    ~((m:num) = 0) /\ (n:num) < (p:num)
    ==> (m:num) * (n:num) < (m:num) * (p:num) [1]
proof
  !(n:num) (m:num) (p:num).
      ~((m:num) = 0) /\ (n:num) < (p:num)
      ==> (m:num) * (n:num) < (m:num) * (p:num) [2]
  proof
    let n m p be num;
    ~((n:num) = (p:num))
    ==> (n:num) <= (p:num)
    ==> ~((m:num) = 0)
    ==> (m:num) * (n:num) <= (m:num) * (p:num) /\
        ~((m:num) * (n:num) = (m:num) * (p:num)) [3]
    proof
      assume ~((n:num) = (p:num)) [4];
      assume (n:num) <= (p:num) [5];
      assume ~((m:num) = 0) [6];
      (m:num) <= (m:num) /\ (n:num) <= (p:num) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),6,5,4;
      (m:num) * (n:num) <= (m:num) * (p:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_MULT2),6,5,4,7;
      ~((m:num) * (n:num) = (m:num) * (p:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EQ_MULT_LCANCEL]),6,5,4;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,5,4,8,9;
    ~((m:num) = 0) /\ (n:num) <= (p:num) /\ ~((n:num) = (p:num))
    ==> (m:num) * (n:num) <= (m:num) * (p:num) /\
        ~((m:num) * (n:num) = (m:num) * (p:num)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_LE]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let LE_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n) <= (m * p) <=> (m = 0) \/ n <= p`,
  ("@binding:arith.ml:590:4:LE_MULT_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (n:num) <= (m:num) * (p:num)) =
    ((m:num) = 0 \/ (n:num) <= (p:num)) [1]
proof
  (0 * 0 <= 0 * 0) = (0 = 0 \/ 0 <= 0) [2]
    by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  !(p:num).
      (0 * 0 <= 0 * (p:num)) = (0 = 0 \/ 0 <= (p:num))
      ==> (0 * 0 <= 0 * (SUC:num->num) (p:num)) =
          (0 = 0 \/ 0 <= (SUC:num->num) (p:num)) [3]
  proof
    let p be num;
    assume (0 * 0 <= 0 * (p:num)) = (0 = 0 \/ 0 <= (p:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),4;
  !(n:num).
      (!(p:num).
           (0 * (n:num) <= 0 * (p:num)) = (0 = 0 \/ (n:num) <= (p:num)))
      ==> (0 * (SUC:num->num) (n:num) <= 0 * 0) =
          (0 = 0 \/ (SUC:num->num) (n:num) <= 0) [5]
  proof
    let n be num;
    assume !(p:num).
               (0 * (n:num) <= 0 * (p:num)) =
               (0 = 0 \/ (n:num) <= (p:num)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),6;
  !(n:num) (p:num).
      (0 * (SUC:num->num) (n:num) <= 0 * (p:num)) =
      (0 = 0 \/ (SUC:num->num) (n:num) <= (p:num))
      ==> (!(p':num).
               (0 * (n:num) <= 0 * (p':num)) =
               (0 = 0 \/ (n:num) <= (p':num)))
      ==> (0 * (SUC:num->num) (n:num) <= 0 * (SUC:num->num) (p:num)) =
          (0 = 0 \/ (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)) [7]
  proof
    let n p be num;
    assume (0 * (SUC:num->num) (n:num) <= 0 * (p:num)) =
           (0 = 0 \/ (SUC:num->num) (n:num) <= (p:num)) [8];
    assume !(p:num).
               (0 * (n:num) <= 0 * (p:num)) =
               (0 = 0 \/ (n:num) <= (p:num)) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),9,8;
  !(m:num).
      (!(n:num) (p:num).
           ((m:num) * (n:num) <= (m:num) * (p:num)) =
           ((m:num) = 0 \/ (n:num) <= (p:num)))
      ==> ((SUC:num->num) (m:num) * 0 <= (SUC:num->num) (m:num) * 0) =
          ((SUC:num->num) (m:num) = 0 \/ 0 <= 0) [10]
  proof
    let m be num;
    assume !(n:num) (p:num).
               ((m:num) * (n:num) <= (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n:num) <= (p:num)) [11];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),11;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) * 0 <= (SUC:num->num) (m:num) * (p:num)) =
      ((SUC:num->num) (m:num) = 0 \/ 0 <= (p:num))
      ==> (!(n:num) (p':num).
               ((m:num) * (n:num) <= (m:num) * (p':num)) =
               ((m:num) = 0 \/ (n:num) <= (p':num)))
      ==> ((SUC:num->num) (m:num) * 0 <=
           (SUC:num->num) (m:num) * (SUC:num->num) (p:num)) =
          ((SUC:num->num) (m:num) = 0 \/ 0 <= (SUC:num->num) (p:num)) [12]
  proof
    let m p be num;
    assume ((SUC:num->num) (m:num) * 0 <=
            (SUC:num->num) (m:num) * (p:num)) =
           ((SUC:num->num) (m:num) = 0 \/ 0 <= (p:num)) [13];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) <= (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n:num) <= (p:num)) [14];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),14,13;
  !(m:num) (n:num).
      (!(p:num).
           ((SUC:num->num) (m:num) * (n:num) <=
            (SUC:num->num) (m:num) * (p:num)) =
           ((SUC:num->num) (m:num) = 0 \/ (n:num) <= (p:num)))
      ==> (!(n':num) (p:num).
               ((m:num) * (n':num) <= (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n':num) <= (p:num)))
      ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <=
           (SUC:num->num) (m:num) * 0) =
          ((SUC:num->num) (m:num) = 0 \/ (SUC:num->num) (n:num) <= 0) [15]
  proof
    let m n be num;
    assume !(p:num).
               ((SUC:num->num) (m:num) * (n:num) <=
                (SUC:num->num) (m:num) * (p:num)) =
               ((SUC:num->num) (m:num) = 0 \/ (n:num) <= (p:num)) [16];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) <= (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n:num) <= (p:num)) [17];
    ((SUC:num->num) ((m:num) + (m:num) * (n:num) + (n:num)) = 0) =
    (SUC:num->num) (n:num) =
    0 [18]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]),17,16;
    ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) <= 0) =
    ((SUC:num->num) (n:num) <= 0) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE; LE_ADD_LCANCEL; GSYM ADD_ASSOC]),17,16,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),17,16,19;
  !(m:num) (n:num) (p:num).
      ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <=
       (SUC:num->num) (m:num) * (p:num)) =
      ((SUC:num->num) (m:num) = 0 \/ (SUC:num->num) (n:num) <= (p:num))
      ==> (!(p':num).
               ((SUC:num->num) (m:num) * (n:num) <=
                (SUC:num->num) (m:num) * (p':num)) =
               ((SUC:num->num) (m:num) = 0 \/ (n:num) <= (p':num)))
      ==> (!(n':num) (p':num).
               ((m:num) * (n':num) <= (m:num) * (p':num)) =
               ((m:num) = 0 \/ (n':num) <= (p':num)))
      ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <=
           (SUC:num->num) (m:num) * (SUC:num->num) (p:num)) =
          ((SUC:num->num) (m:num) = 0 \/
           (SUC:num->num) (n:num) <= (SUC:num->num) (p:num)) [20]
  proof
    let m n p be num;
    assume ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <=
            (SUC:num->num) (m:num) * (p:num)) =
           ((SUC:num->num) (m:num) = 0 \/
            (SUC:num->num) (n:num) <= (p:num)) [21];
    assume !(p:num).
               ((SUC:num->num) (m:num) * (n:num) <=
                (SUC:num->num) (m:num) * (p:num)) =
               ((SUC:num->num) (m:num) = 0 \/ (n:num) <= (p:num)) [22];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) <= (m:num) * (p:num)) =
               ((m:num) = 0 \/ (n:num) <= (p:num)) [23];
    ((m:num) * (n:num) + (n:num) <= (m:num) * (p:num) + (p:num)) =
    ((n:num) <= (p:num)) [24]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]),23,22,21;
    (((m:num) + (m:num) * (n:num)) + (n:num) <=
     ((m:num) + (m:num) * (p:num)) + (p:num)) =
    ((n:num) <= (p:num)) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE; LE_ADD_LCANCEL; GSYM ADD_ASSOC]),23,22,21,24;
    ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) <=
     (SUC:num->num) (((m:num) + (m:num) * (p:num)) + (p:num))) =
    ((SUC:num->num) (n:num) <= (SUC:num->num) (p:num)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_SUC]),23,22,21,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC]),23,22,21,26;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,7,10,12,15,20;
|miz}));;

let LE_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p) <= (n * p) <=> (m <= n) \/ (p = 0)`,
  ("@binding:arith.ml:598:4:LE_MULT_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (p:num) <= (n:num) * (p:num)) =
    ((m:num) <= (n:num) \/ (p:num) = 0) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) * (m:num) <= (p:num) * (n:num)) =
      ((p:num) = 0 \/ (m:num) <= (n:num)) [2]
    by MATCH_ACCEPT_TAC LE_MULT_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM; DISJ_SYM]),2;
|miz}));;

let LT_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n) < (m * p) <=> ~(m = 0) /\ n < p`,
  ("@binding:arith.ml:603:4:LT_MULT_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (n:num) < (m:num) * (p:num)) =
    (~((m:num) = 0) /\ (n:num) < (p:num)) [1]
proof
  (0 * 0 < 0 * 0) = (~(0 = 0) /\ 0 < 0) [2]
    by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  !(p:num).
      (0 * 0 < 0 * (p:num)) = (~(0 = 0) /\ 0 < (p:num))
      ==> (0 * 0 < 0 * (SUC:num->num) (p:num)) =
          (~(0 = 0) /\ 0 < (SUC:num->num) (p:num)) [3]
  proof
    let p be num;
    assume (0 * 0 < 0 * (p:num)) = (~(0 = 0) /\ 0 < (p:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),4;
  !(n:num).
      (!(p:num).
           (0 * (n:num) < 0 * (p:num)) =
           (~(0 = 0) /\ (n:num) < (p:num)))
      ==> (0 * (SUC:num->num) (n:num) < 0 * 0) =
          (~(0 = 0) /\ (SUC:num->num) (n:num) < 0) [5]
  proof
    let n be num;
    assume !(p:num).
               (0 * (n:num) < 0 * (p:num)) =
               (~(0 = 0) /\ (n:num) < (p:num)) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),6;
  !(n:num) (p:num).
      (0 * (SUC:num->num) (n:num) < 0 * (p:num)) =
      (~(0 = 0) /\ (SUC:num->num) (n:num) < (p:num))
      ==> (!(p':num).
               (0 * (n:num) < 0 * (p':num)) =
               (~(0 = 0) /\ (n:num) < (p':num)))
      ==> (0 * (SUC:num->num) (n:num) < 0 * (SUC:num->num) (p:num)) =
          (~(0 = 0) /\ (SUC:num->num) (n:num) < (SUC:num->num) (p:num)) [7]
  proof
    let n p be num;
    assume (0 * (SUC:num->num) (n:num) < 0 * (p:num)) =
           (~(0 = 0) /\ (SUC:num->num) (n:num) < (p:num)) [8];
    assume !(p:num).
               (0 * (n:num) < 0 * (p:num)) =
               (~(0 = 0) /\ (n:num) < (p:num)) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),9,8;
  !(m:num).
      (!(n:num) (p:num).
           ((m:num) * (n:num) < (m:num) * (p:num)) =
           (~((m:num) = 0) /\ (n:num) < (p:num)))
      ==> ((SUC:num->num) (m:num) * 0 < (SUC:num->num) (m:num) * 0) =
          (~((SUC:num->num) (m:num) = 0) /\ 0 < 0) [10]
  proof
    let m be num;
    assume !(n:num) (p:num).
               ((m:num) * (n:num) < (m:num) * (p:num)) =
               (~((m:num) = 0) /\ (n:num) < (p:num)) [11];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),11;
  !(m:num) (p:num).
      ((SUC:num->num) (m:num) * 0 < (SUC:num->num) (m:num) * (p:num)) =
      (~((SUC:num->num) (m:num) = 0) /\ 0 < (p:num))
      ==> (!(n:num) (p':num).
               ((m:num) * (n:num) < (m:num) * (p':num)) =
               (~((m:num) = 0) /\ (n:num) < (p':num)))
      ==> ((SUC:num->num) (m:num) * 0 <
           (SUC:num->num) (m:num) * (SUC:num->num) (p:num)) =
          (~((SUC:num->num) (m:num) = 0) /\ 0 < (SUC:num->num) (p:num)) [12]
  proof
    let m p be num;
    assume ((SUC:num->num) (m:num) * 0 <
            (SUC:num->num) (m:num) * (p:num)) =
           (~((SUC:num->num) (m:num) = 0) /\ 0 < (p:num)) [13];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) < (m:num) * (p:num)) =
               (~((m:num) = 0) /\ (n:num) < (p:num)) [14];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),14,13;
  !(m:num) (n:num).
      (!(p:num).
           ((SUC:num->num) (m:num) * (n:num) <
            (SUC:num->num) (m:num) * (p:num)) =
           (~((SUC:num->num) (m:num) = 0) /\ (n:num) < (p:num)))
      ==> (!(n':num) (p:num).
               ((m:num) * (n':num) < (m:num) * (p:num)) =
               (~((m:num) = 0) /\ (n':num) < (p:num)))
      ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <
           (SUC:num->num) (m:num) * 0) =
          (~((SUC:num->num) (m:num) = 0) /\ (SUC:num->num) (n:num) < 0) [15]
  proof
    let m n be num;
    assume !(p:num).
               ((SUC:num->num) (m:num) * (n:num) <
                (SUC:num->num) (m:num) * (p:num)) =
               (~((SUC:num->num) (m:num) = 0) /\ (n:num) < (p:num)) [16];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) < (m:num) * (p:num)) =
               (~((m:num) = 0) /\ (n:num) < (p:num)) [17];
    ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) < 0) =
    ((SUC:num->num) (n:num) < 0) [18]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LT; LT_ADD_LCANCEL; GSYM ADD_ASSOC]),17,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),17,16,18;
  !(m:num) (n:num) (p:num).
      ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <
       (SUC:num->num) (m:num) * (p:num)) =
      (~((SUC:num->num) (m:num) = 0) /\
       (SUC:num->num) (n:num) < (p:num))
      ==> (!(p':num).
               ((SUC:num->num) (m:num) * (n:num) <
                (SUC:num->num) (m:num) * (p':num)) =
               (~((SUC:num->num) (m:num) = 0) /\ (n:num) < (p':num)))
      ==> (!(n':num) (p':num).
               ((m:num) * (n':num) < (m:num) * (p':num)) =
               (~((m:num) = 0) /\ (n':num) < (p':num)))
      ==> ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <
           (SUC:num->num) (m:num) * (SUC:num->num) (p:num)) =
          (~((SUC:num->num) (m:num) = 0) /\
           (SUC:num->num) (n:num) < (SUC:num->num) (p:num)) [19]
  proof
    let m n p be num;
    assume ((SUC:num->num) (m:num) * (SUC:num->num) (n:num) <
            (SUC:num->num) (m:num) * (p:num)) =
           (~((SUC:num->num) (m:num) = 0) /\
            (SUC:num->num) (n:num) < (p:num)) [20];
    assume !(p:num).
               ((SUC:num->num) (m:num) * (n:num) <
                (SUC:num->num) (m:num) * (p:num)) =
               (~((SUC:num->num) (m:num) = 0) /\ (n:num) < (p:num)) [21];
    assume !(n:num) (p:num).
               ((m:num) * (n:num) < (m:num) * (p:num)) =
               (~((m:num) = 0) /\ (n:num) < (p:num)) [22];
    ((m:num) * (n:num) + (n:num) < (m:num) * (p:num) + (p:num)) =
    ((n:num) < (p:num)) [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]),22,21,20;
    (((m:num) + (m:num) * (n:num)) + (n:num) <
     ((m:num) + (m:num) * (p:num)) + (p:num)) =
    ((n:num) < (p:num)) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT; LT_ADD_LCANCEL; GSYM ADD_ASSOC]),22,21,20,23;
    ((SUC:num->num) (((m:num) + (m:num) * (n:num)) + (n:num)) <
     (SUC:num->num) (((m:num) + (m:num) * (p:num)) + (p:num))) =
    ((SUC:num->num) (n:num) < (SUC:num->num) (p:num)) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT_SUC]),22,21,20,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC]),22,21,20,25;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT INDUCT_TAC),2,3,5,7,10,12,15,19;
|miz}));;

let LT_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p) < (n * p) <=> (m < n) /\ ~(p = 0)`,
  ("@binding:arith.ml:611:4:LT_MULT_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (p:num) < (n:num) * (p:num)) =
    ((m:num) < (n:num) /\ ~((p:num) = 0)) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) * (m:num) < (p:num) * (n:num)) =
      (~((p:num) = 0) /\ (m:num) < (n:num)) [2]
    by MATCH_ACCEPT_TAC LT_MULT_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM; CONJ_SYM]),2;
|miz}));;

let LT_MULT2 = Miz3_inline.prove
 (`!m n p q. m < n /\ p < q ==> m * p < n * q`,
  ("@binding:arith.ml:616:4:LT_MULT2:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) < (n:num) /\ (p:num) < (q:num)
    ==> (m:num) * (p:num) < (n:num) * (q:num) [1]
proof
  !(m:num) (p:num) (n:num) (q:num).
      (p:num) < (q:num)
      ==> (m:num) < (n:num)
      ==> (m:num) * (p:num) < (n:num) * (q:num) [2]
  proof
    let m p n q be num;
    assume (p:num) < (q:num) [3];
    assume (m:num) < (n:num) [4];
    ~ ~((n:num) = 0) ==> ~((m:num) < (n:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [LT]),3;
    (m:num) < (n:num) ==> ~((n:num) = 0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),3,5;
    ~((n:num) = 0) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "m < n")),4,3,6;
    (m:num) * (p:num) <= (n:num) * (p:num) /\
    (n:num) * (p:num) < (n:num) * (q:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_MULT_RCANCEL; LT_IMP_LE; LT_MULT_LCANCEL]),4,3,7;
    ?(n':num).
        (m:num) * (p:num) <= (n':num) /\ (n':num) < (n:num) * (q:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n * p")),4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LET_TRANS),4,3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LE_SQUARE_REFL = Miz3_inline.prove
 (`!n. n <= n * n`,
  ("@binding:arith.ml:623:4:LE_SQUARE_REFL:0", {miz|!(n:num). (n:num) <= (n:num) * (n:num) [1]
proof
  0 <= 0 * 0 [2] by REWRITE_TAC [MULT_CLAUSES; LE_0; LE_ADDR];
  !(n:num).
      (n:num) <= (n:num) * (n:num)
      ==> (SUC:num->num) (n:num) <=
          (SUC:num->num) (n:num) * (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (n:num) <= (n:num) * (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; LE_0; LE_ADDR]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LT_POW2_REFL = Miz3_inline.prove
 (`!n. n < 2 EXP n`,
  ("@binding:arith.ml:627:4:LT_POW2_REFL:0", {miz|!(n:num). (n:num) < 2 EXP (n:num) [1]
proof
  0 < 1 [2] by REWRITE_TAC [ONE; LT];
  0 < 2 EXP 0 [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP]),2;
  !(n:num).
      (n:num) < 2 EXP (n:num)
      ==> (SUC:num->num) (n:num) < 2 EXP (SUC:num->num) (n:num) [4]
  proof
    let n be num;
    assume (n:num) < 2 EXP (n:num) [5];
    0 < (SUC:num->num) 1 EXP (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [EXP_EQ_0; LE_1; NOT_SUC]),5;
    (n:num) < 2 EXP (n:num) /\ (SUC:num->num) 0 <= 2 EXP (n:num) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_SUC_LT; TWO]),5,6;
    (n:num) + (SUC:num->num) 0 < 2 EXP (n:num) + 2 EXP (n:num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LTE_ADD2),5,7;
    (n:num) + 1 < 2 EXP (n:num) + 2 EXP (n:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ONE; LT]),5,8;
    (SUC:num->num) (n:num) < 2 * 2 EXP (n:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_2; ADD1]),5,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP]),5,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful "without loss of generality" lemmas.                               *)
(* ------------------------------------------------------------------------- *)

let WLOG_LE = Miz3_inline.prove
 (`(!m n. P m n <=> P n m) /\ (!m n. m <= n ==> P m n) ==> !m n. P m n`,
  ("@binding:arith.ml:638:4:WLOG_LE:0", {miz|parameter P be num->num->bool;
(!(m:num) (n:num).
     (P:num->num->bool) (m:num) (n:num) =
     (P:num->num->bool) (n:num) (m:num)) /\
(!(m:num) (n:num).
     (m:num) <= (n:num) ==> (P:num->num->bool) (m:num) (n:num))
==> (!(m:num) (n:num). (P:num->num->bool) (m:num) (n:num)) [1] by MESON_TAC [LE_CASES];
|miz}));;

let WLOG_LT = Miz3_inline.prove
 (`(!m. P m m) /\ (!m n. P m n <=> P n m) /\ (!m n. m < n ==> P m n)
   ==> !m y. P m y`,
  ("@binding:arith.ml:642:4:WLOG_LT:0", {miz|parameter P be num->num->bool;
(!(m:num). (P:num->num->bool) (m:num) (m:num)) /\
(!(m:num) (n:num).
     (P:num->num->bool) (m:num) (n:num) =
     (P:num->num->bool) (n:num) (m:num)) /\
(!(m:num) (n:num).
     (m:num) < (n:num) ==> (P:num->num->bool) (m:num) (n:num))
==> (!(m:num) (y:num). (P:num->num->bool) (m:num) (y:num)) [1] by MESON_TAC [LT_CASES];
|miz}));;

let WLOG_LE_3 = Miz3_inline.prove
 (`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  ("@binding:arith.ml:647:4:WLOG_LE_3:0", {miz|!(P:num->num->num->bool).
    (!(x:num) (y:num) (z:num).
         (P:num->num->num->bool) (x:num) (y:num) (z:num)
         ==> (P:num->num->num->bool) (y:num) (x:num) (z:num) /\
             (P:num->num->num->bool) (x:num) (z:num) (y:num)) /\
    (!(x:num) (y:num) (z:num).
         (x:num) <= (y:num) /\ (y:num) <= (z:num)
         ==> (P:num->num->num->bool) (x:num) (y:num) (z:num))
    ==> (!(x:num) (y:num) (z:num).
             (P:num->num->num->bool) (x:num) (y:num) (z:num)) [1] by MESON_TAC [LE_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of least and greatest elements of (finite) set.                 *)
(* ------------------------------------------------------------------------- *)

let num_WF = Miz3_inline.prove
 (`!P. (!n. (!m. m < n ==> P m) ==> P n) ==> !n. P n`,
  ("@binding:arith.ml:657:4:num_WF:0", {miz|!(P:num->bool).
    (!(n:num).
         (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  ((!(n:num).
        (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
        ==> (!(m:num).
                 (m:num) = (n:num) \/ (m:num) < (n:num)
                 ==> (P:num->bool) (m:num)))
   ==> (!(n:num) (m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num)))
  ==> (!(n:num).
           (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
           ==> (P:num->bool) (n:num))
  ==> (!(n:num). (P:num->bool) (n:num)) [2] by MESON_TAC [LT];
  ((\(n:num). !(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num)) 0 /\
   (!(n:num).
        (\(n':num).
             !(m:num). (m:num) < (n':num) ==> (P:num->bool) (m:num))
        (n:num)
        ==> (\(n':num).
                 !(m:num). (m:num) < (n':num) ==> (P:num->bool) (m:num))
            ((SUC:num->num) (n:num)))
   ==> (!(n:num).
            (\(n':num).
                 !(m:num). (m:num) < (n':num) ==> (P:num->bool) (m:num))
            (n:num)))
  ==> (!(n:num).
           (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
           ==> (P:num->bool) (n:num))
  ==> (!(n:num). (P:num->bool) (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT; BETA_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "\\n. !m. m < n ==> P m") num_INDUCTION)),3;
|miz}));;

let num_WOP = Miz3_inline.prove
 (`!P. (?n. P n) <=> (?n. P(n) /\ !m. m < n ==> ~P(m))`,
  ("@binding:arith.ml:662:4:num_WOP:0", {miz|!(P:num->bool).
    (?(n:num). (P:num->bool) (n:num)) =
    (?(n:num).
         (P:num->bool) (n:num) /\
         (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))) [1]
proof
  let P be num->bool;
  (!(n:num).
       ~((P:num->bool) (n:num) /\
         (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))))
  ==> (!(n:num). ~(P:num->bool) (n:num)) [2]
  proof
    assume !(n:num).
               ~((P:num->bool) (n:num) /\
                 (!(m:num).
                      (m:num) < (n:num) ==> ~(P:num->bool) (m:num))) [3];
    !(n:num).
        (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))
        ==> ~(P:num->bool) (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC num_WF),3,4;
  ~(?(n:num).
        (P:num->bool) (n:num) /\
        (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num)))
  ==> ~(?(n:num). (P:num->bool) (n:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2;
  (?(n:num). (P:num->bool) (n:num))
  ==> (?(n:num).
           (P:num->bool) (n:num) /\
           (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),5;
  (?(n:num).
       (P:num->bool) (n:num) /\
       (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num)))
  ==> (?(n:num). (P:num->bool) (n:num)) [7] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,7;
|miz}));;

let num_MAX = Miz3_inline.prove
 (`!P. (?x. P x) /\ (?M. !x. P x ==> x <= M) <=>
       ?m. P m /\ (!x. P x ==> x <= m)`,
  ("@binding:arith.ml:668:4:num_MAX:0", {miz|!(P:num->bool).
    ((?(x:num). (P:num->bool) (x:num)) /\
     (?(M:num). !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (M:num))) =
    (?(m:num).
         (P:num->bool) (m:num) /\
         (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))) [1]
proof
  let P be num->bool;
  !(a:num).
      (P:num->bool) (a:num)
      ==> (?(M:num).
               !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (M:num))
      ==> (?(m:num).
               (P:num->bool) (m:num) /\
               (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))) [2]
  proof
    let a be num;
    assume (P:num->bool) (a:num) [3];
    !(m:num).
        (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
        (!(m':num).
             (m':num) < (m:num)
             ==> ~(!(x:num).
                       (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
        ==> (?(m':num).
                 (P:num->bool) (m':num) /\
                 (!(x:num).
                      (P:num->bool) (x:num) ==> (x:num) <= (m':num))) [4]
    proof
      let m be num;
      (P:num->bool) 0 ==> (P:num->bool) 0 [5]
      proof
        assume (P:num->bool) 0 [6];
      qed by MIZ3_HOL_CONTEXT [""] (POP_ASSUM ACCEPT_TAC),6;
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) = 0)
      ==> (P:num->bool) 0 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (IMP_RES_THEN SUBST_ALL_TAC)),3,5;
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= 0) /\
      (!(m':num).
           (m':num) < 0
           ==> ~(!(x:num).
                     (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
      ==> (P:num->bool) 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE; LT]),3,7;
      !(m:num).
          ((!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
           (!(m':num).
                (m':num) < (m:num)
                ==> ~(!(x:num).
                          (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
           ==> (P:num->bool) (m:num))
          ==> (!(x:num).
                   (P:num->bool) (x:num)
                   ==> (x:num) <= (SUC:num->num) (m:num)) /\
              (!(m':num).
                   (m':num) < (SUC:num->num) (m:num)
                   ==> ~(!(x:num).
                             (P:num->bool) (x:num)
                             ==> (x:num) <= (m':num)))
          ==> (P:num->bool) ((SUC:num->num) (m:num)) [9]
      proof
        let m be num;
        assume (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
               (!(m':num).
                    (m':num) < (m:num)
                    ==> ~(!(x:num).
                              (P:num->bool) (x:num)
                              ==> (x:num) <= (m':num)))
               ==> (P:num->bool) (m:num) [10];
        (!(x:num).
             (P:num->bool) (x:num)
             ==> (x:num) <= (SUC:num->num) (m:num))
        ==> ((m:num) < (SUC:num->num) (m:num)
             ==> ~(!(x:num).
                       (P:num->bool) (x:num) ==> (x:num) <= (m:num)))
        ==> (P:num->bool) ((SUC:num->num) (m:num)) [11]
        proof
          assume !(x:num).
                     (P:num->bool) (x:num)
                     ==> (x:num) <= (SUC:num->num) (m:num) [12];
          ~(P:num->bool) ((SUC:num->num) (m:num))
          ==> ~ ~(!(x:num).
                      (P:num->bool) (x:num) ==> (x:num) <= (m:num)) [13]
          proof
            assume ~(P:num->bool) ((SUC:num->num) (m:num)) [14];
            !(p:num). (P:num->bool) (p:num) ==> (p:num) <= (m:num) [15]
            proof
              let p be num;
              (p:num) = (SUC:num->num) (m:num)
              ==> ((P:num->bool) (p:num)
                   ==> (p:num) = (SUC:num->num) (m:num) \/
                       (p:num) <= (m:num))
              ==> (P:num->bool) (p:num)
              ==> (p:num) <= (m:num) [16]
              proof
                assume (p:num) = (SUC:num->num) (m:num) [17];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,10,12,14,17;
              ~((p:num) = (SUC:num->num) (m:num))
              ==> ((P:num->bool) (p:num)
                   ==> (p:num) = (SUC:num->num) (m:num) \/
                       (p:num) <= (m:num))
              ==> (P:num->bool) (p:num)
              ==> (p:num) <= (m:num) [18]
              proof
                assume ~((p:num) = (SUC:num->num) (m:num)) [19];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,10,12,14,19;
              ((P:num->bool) (p:num)
               ==> (p:num) = (SUC:num->num) (m:num) \/
                   (p:num) <= (m:num))
              ==> (P:num->bool) (p:num)
              ==> (p:num) <= (m:num) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = SUC m")),3,10,12,14,16,18;
              ((P:num->bool) (p:num)
               ==> (p:num) <= (SUC:num->num) (m:num))
              ==> (P:num->bool) (p:num)
              ==> (p:num) <= (m:num) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE]),3,10,12,14,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),3,10,12,14,21;
            !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),3,10,12,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),3,10,12,14,22;
          ~(!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))
          ==> (P:num->bool) ((SUC:num->num) (m:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),3,10,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT]),3,10,12,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "m:num"))))),3,10,11;
      !(m:num).
          (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
          (!(m':num).
               (m':num) < (m:num)
               ==> ~(!(x:num).
                         (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
          ==> (P:num->bool) (m:num) [24]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,8,9;
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
      (!(m':num).
           (m':num) < (m:num)
           ==> ~(!(x:num).
                     (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
      ==> (P:num->bool) (m:num) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "m:num"), (parse_term "m:num"))),3,24;
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) /\
      (!(m':num).
           (m':num) < (m:num)
           ==> ~(!(x:num).
                     (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
      ==> (P:num->bool) (m:num) /\
          (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a /\\ b ==> c /\\ a) <=> (a /\\ b ==> c)")]),3,25;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (EXISTS_TAC (parse_term "m:num")) (MP_TAC th))),3,26;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "m:num") MP_TAC)
     (ONCE_REWRITE_RULE [num_WOP]))),3,4;
  (?(x:num). (P:num->bool) (x:num)) /\
  (?(M:num). !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (M:num))
  ==> (?(m:num).
           (P:num->bool) (m:num) /\
           (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "a:num")) MP_TAC)),2;
  !(m:num).
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))
      ==> (P:num->bool) (m:num)
      ==> (?(x:num). (P:num->bool) (x:num)) [28]
  proof
    let m be num;
    assume !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num) [29];
    assume (P:num->bool) (m:num) [30];
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m:num")),30,29,30;
  !(m:num).
      (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num))
      ==> (P:num->bool) (m:num)
      ==> (?(M:num).
               !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (M:num)) [31]
  proof
    let m be num;
    assume !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num) [32];
    assume (P:num->bool) (m:num) [33];
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m:num")),33,32,32;
  (?(m:num).
       (P:num->bool) (m:num) /\
       (!(x:num). (P:num->bool) (x:num) ==> (x:num) <= (m:num)))
  ==> (?(x:num). (P:num->bool) (x:num)) /\
      (?(M:num).
           !(x:num). (P:num->bool) (x:num) ==> (x:num) <= (M:num)) [34]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),28,31;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),27,34;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other variants of induction.                                              *)
(* ------------------------------------------------------------------------- *)

let LE_INDUCT = Miz3_inline.prove
 (`!P. (!m:num. P m m) /\
       (!m n. m <= n /\ P m n ==> P m (SUC n))
       ==> (!m n. m <= n ==> P m n)`,
   ("@binding:arith.ml:690:4:LE_INDUCT:0", {miz|!(P:num->num->bool).
    (!(m:num). (P:num->num->bool) (m:num) (m:num)) /\
    (!(m:num) (n:num).
         (m:num) <= (n:num) /\ (P:num->num->bool) (m:num) (n:num)
         ==> (P:num->num->bool) (m:num) ((SUC:num->num) (n:num)))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num) ==> (P:num->num->bool) (m:num) (n:num)) [1]
proof
  let P be num->num->bool;
  (!(m:num) (d:num).
       (P:num->num->bool) (m:num) ((m:num) + (d:num))
       ==> (P:num->num->bool) (m:num)
           ((SUC:num->num) ((m:num) + (d:num))))
  ==> (!(m:num). (P:num->num->bool) (m:num) (m:num))
  ==> (!(m:num) (d:num).
           (P:num->num->bool) (m:num) ((m:num) + (d:num))) [2]
  proof
    assume !(m:num) (d:num).
               (P:num->num->bool) (m:num) ((m:num) + (d:num))
               ==> (P:num->num->bool) (m:num)
                   ((SUC:num->num) ((m:num) + (d:num))) [3];
    assume !(m:num). (P:num->num->bool) (m:num) (m:num) [4];
    let m be num;
    (P:num->num->bool) (m:num) ((m:num) + 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ADD_CLAUSES]),4,3;
    !(d:num).
        (P:num->num->bool) (m:num) ((m:num) + (d:num))
        ==> (P:num->num->bool) (m:num)
            ((m:num) + (SUC:num->num) (d:num)) [6]
    proof
      let d be num;
      assume (P:num->num->bool) (m:num) ((m:num) + (d:num)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [ADD_CLAUSES]),4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,5,6;
  (!(m:num). (P:num->num->bool) (m:num) (m:num))
  ==> (!(m:num) (d:num).
           (P:num->num->bool) (m:num) ((m:num) + (d:num))
           ==> (P:num->num->bool) (m:num)
               ((SUC:num->num) ((m:num) + (d:num))))
  ==> (!(m:num) (d:num).
           (P:num->num->bool) (m:num) ((m:num) + (d:num))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [IMP_CONJ;
  MESON [LE_EXISTS]
    (parse_term "(!m n:num. m <= n ==> R m n) <=> (!m d. R m (m + d))")]),9;
|miz}));;

let num_INDUCTION_DOWN = Miz3_inline.prove
 (`!(P:num->bool) m.
        (!n. m <= n ==> P n) /\
        (!n. n < m /\ P(n + 1) ==> P n)
        ==> !n. P n`,
  ("@binding:arith.ml:699:4:num_INDUCTION_DOWN:0", {miz|!(P:num->bool) (m:num).
    (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
    (!(n:num).
         (n:num) < (m:num) /\ (P:num->bool) ((n:num) + 1)
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  !(m:num) (P:num->bool).
      (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
      (!(n:num).
           (n:num) < (m:num) /\ (P:num->bool) ((SUC:num->num) (n:num))
           ==> (P:num->bool) (n:num))
      ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    let m be num;
    let P be num->bool;
    (!(n:num).
         (n:num) < (m:num) /\ (P:num->bool) ((SUC:num->num) (n:num))
         ==> (P:num->bool) (n:num))
    ==> (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [3]
    proof
      assume !(n:num).
                 (n:num) < (m:num) /\
                 (P:num->bool) ((SUC:num->num) (n:num))
                 ==> (P:num->bool) (n:num) [4];
      assume !(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num) [5];
      (?(M:num). !(n:num). (M:num) < (n:num) ==> (P:num->bool) (n:num)) /\
      (!(m:num).
           (!(n:num). (m:num) < (n:num) ==> (P:num->bool) (n:num))
           ==> (P:num->bool) (m:num)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LTE_CASES; LT; LT_IMP_LE]),5,4;
      (?(M:num).
           !(n:num). ~((n:num) <= (M:num)) ==> (P:num->bool) (n:num)) /\
      ~(?(m:num).
            ~(P:num->bool) (m:num) /\
            (!(n:num). ~((n:num) <= (m:num)) ==> (P:num->bool) (n:num))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [NOT_EXISTS_THM; TAUT (parse_term "~(~p /\\ q) <=> q ==> p"); NOT_LE]),5,4,6;
      (?(M:num).
           !(n:num). ~(P:num->bool) (n:num) ==> (n:num) <= (M:num)) /\
      ~(?(m:num).
            ~(P:num->bool) (m:num) /\
            (!(n:num). ~(P:num->bool) (n:num) ==> (n:num) <= (m:num))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~p ==> q <=> ~q ==> p")]),5,4,7;
      ((?(n:num). ~(P:num->bool) (n:num)) /\
       (?(M:num).
            !(n:num). ~(P:num->bool) (n:num) ==> (n:num) <= (M:num))) =
      (?(m:num).
           ~(P:num->bool) (m:num) /\
           (!(n:num). ~(P:num->bool) (n:num) ==> (n:num) <= (m:num)))
      ==> ~(?(n:num). ~(P:num->bool) (n:num)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "q /\\ ~r ==> (p /\\ q <=> r) ==> ~p"))),5,4,8;
      ~(?(n:num). ~(P:num->bool) (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand lhand) num_MAX)) rand) snd)),5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "(!x. P x) <=> ~(?x. ~P x)")]),5,4,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(P:num->bool) (m:num).
      (!(n:num). (m:num) <= (n:num) ==> (P:num->bool) (n:num)) /\
      (!(n:num).
           (n:num) < (m:num) /\ (P:num->bool) ((SUC:num->num) (n:num))
           ==> (P:num->bool) (n:num))
      ==> (!(n:num). (P:num->bool) (n:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1]),11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Oddness and evenness (recursively rather than inductively!)               *)
(* ------------------------------------------------------------------------- *)

let EVEN = new_recursive_definition num_RECURSION
  `(EVEN 0 <=> T) /\
   (!n. EVEN (SUC n) <=> ~(EVEN n))`;;

let ODD = new_recursive_definition num_RECURSION
  `(ODD 0 <=> F) /\
   (!n. ODD (SUC n) <=> ~(ODD n))`;;

let NOT_EVEN = Miz3_inline.prove
 (`!n. ~(EVEN n) <=> ODD n`,
  ("@binding:arith.ml:724:4:NOT_EVEN:0", {miz|!(n:num). ~(EVEN:num->bool) (n:num) = (ODD:num->bool) (n:num) [1]
proof
  ~(EVEN:num->bool) 0 = (ODD:num->bool) 0 [2]
    by ASM_REWRITE_TAC [EVEN; ODD];
  !(n:num).
      ~(EVEN:num->bool) (n:num) = (ODD:num->bool) (n:num)
      ==> ~(EVEN:num->bool) ((SUC:num->num) (n:num)) =
          (ODD:num->bool) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume ~(EVEN:num->bool) (n:num) = (ODD:num->bool) (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EVEN; ODD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let NOT_ODD = Miz3_inline.prove
 (`!n. ~(ODD n) <=> EVEN n`,
  ("@binding:arith.ml:728:4:NOT_ODD:0", {miz|!(n:num). ~(ODD:num->bool) (n:num) = (EVEN:num->bool) (n:num) [1]
proof
  ~(ODD:num->bool) 0 = (EVEN:num->bool) 0 [2]
    by ASM_REWRITE_TAC [EVEN; ODD];
  !(n:num).
      ~(ODD:num->bool) (n:num) = (EVEN:num->bool) (n:num)
      ==> ~(ODD:num->bool) ((SUC:num->num) (n:num)) =
          (EVEN:num->bool) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume ~(ODD:num->bool) (n:num) = (EVEN:num->bool) (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EVEN; ODD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVEN_OR_ODD = Miz3_inline.prove
 (`!n. EVEN n \/ ODD n`,
  ("@binding:arith.ml:732:4:EVEN_OR_ODD:0", {miz|!(n:num). (EVEN:num->bool) (n:num) \/ (ODD:num->bool) (n:num) [1]
proof
  (EVEN:num->bool) 0 \/ (ODD:num->bool) 0 [2]
    by REWRITE_TAC [EVEN; ODD; NOT_EVEN; NOT_ODD];
  !(n:num).
      (EVEN:num->bool) (n:num) \/ (ODD:num->bool) (n:num)
      ==> (EVEN:num->bool) ((SUC:num->num) (n:num)) \/
          (ODD:num->bool) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (EVEN:num->bool) (n:num) \/ (ODD:num->bool) (n:num) [4];
    (ODD:num->bool) (n:num) \/ (EVEN:num->bool) (n:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [DISJ_SYM]),4,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EVEN; ODD; NOT_EVEN; NOT_ODD]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVEN_AND_ODD = Miz3_inline.prove
 (`!n. ~(EVEN n /\ ODD n)`,
  ("@binding:arith.ml:737:4:EVEN_AND_ODD:0", {miz|!(n:num). ~((EVEN:num->bool) (n:num) /\ (ODD:num->bool) (n:num)) [1] by REWRITE_TAC [GSYM NOT_EVEN; ITAUT (parse_term "~(p /\\ ~p)")];
|miz}));;

let EVEN_ADD = Miz3_inline.prove
 (`!m n. EVEN(m + n) <=> (EVEN m <=> EVEN n)`,
  ("@binding:arith.ml:741:4:EVEN_ADD:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) ((m:num) + (n:num)) =
    (EVEN:num->bool) (m:num) =
    (EVEN:num->bool) (n:num) [1]
proof
  !(n:num).
      (EVEN:num->bool) (0 + (n:num)) =
      (EVEN:num->bool) 0 =
      (EVEN:num->bool) (n:num) [2]
    by ASM_REWRITE_TAC [EVEN; ADD_CLAUSES];
  !(m:num).
      (!(n:num).
           (EVEN:num->bool) ((m:num) + (n:num)) =
           (EVEN:num->bool) (m:num) =
           (EVEN:num->bool) (n:num))
      ==> (!(n:num).
               (EVEN:num->bool) ((SUC:num->num) (m:num) + (n:num)) =
               (EVEN:num->bool) ((SUC:num->num) (m:num)) =
               (EVEN:num->bool) (n:num)) [3]
  proof
    let m be num;
    assume !(n:num).
               (EVEN:num->bool) ((m:num) + (n:num)) =
               (EVEN:num->bool) (m:num) =
               (EVEN:num->bool) (n:num) [4];
    !(p:num).
        ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
        ~(EVEN:num->bool) (m:num) =
        (EVEN:num->bool) (p:num) [5]
    proof
      let p be num;
      !(n:num).
          (EVEN:num->bool) (n:num)
          ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
              ~(EVEN:num->bool) (m:num) =
              (EVEN:num->bool) (p:num) [6]
      proof
        let n be num;
        (EVEN:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [7]
        proof
          assume (EVEN:num->bool) (p:num) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,8;
        ~(EVEN:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [9]
        proof
          assume ~(EVEN:num->bool) (p:num) [10];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,10;
        (ODD:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD)),4,7,11;
      !(n:num).
          (ODD:num->bool) (n:num)
          ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
              ~(EVEN:num->bool) (m:num) =
              (EVEN:num->bool) (p:num) [12]
      proof
        let n be num;
        (EVEN:num->bool) (p:num)
        ==> ~(EVEN:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [13]
        proof
          assume (EVEN:num->bool) (p:num) [14];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,14;
        (EVEN:num->bool) (p:num)
        ==> (ODD:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,13;
        ~(EVEN:num->bool) (p:num)
        ==> ~(EVEN:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [16]
        proof
          assume ~(EVEN:num->bool) (p:num) [17];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,17;
        (ODD:num->bool) (p:num)
        ==> (ODD:num->bool) (n:num)
        ==> ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (p:num)) =
            ~(EVEN:num->bool) (m:num) =
            (EVEN:num->bool) (p:num) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,16;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD)),4,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD)),4,6,12;
    !(n:num).
        ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) =
        ~(EVEN:num->bool) (m:num) =
        (EVEN:num->bool) (n:num) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EVEN; ADD_CLAUSES]),4,19;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVEN_MULT = Miz3_inline.prove
 (`!m n. EVEN(m * n) <=> EVEN(m) \/ EVEN(n)`,
  ("@binding:arith.ml:750:4:EVEN_MULT:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) ((m:num) * (n:num)) =
    ((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)) [1]
proof
  !(n:num).
      (EVEN:num->bool) (0 * (n:num)) =
      ((EVEN:num->bool) 0 \/ (EVEN:num->bool) (n:num)) [2]
    by ASM_REWRITE_TAC [MULT_CLAUSES; EVEN_ADD; EVEN];
  !(m:num).
      (!(n:num).
           (EVEN:num->bool) ((m:num) * (n:num)) =
           ((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)))
      ==> (!(n:num).
               (EVEN:num->bool) ((SUC:num->num) (m:num) * (n:num)) =
               ((EVEN:num->bool) ((SUC:num->num) (m:num)) \/
                (EVEN:num->bool) (n:num))) [3]
  proof
    let m be num;
    assume !(n:num).
               (EVEN:num->bool) ((m:num) * (n:num)) =
               ((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)) [4];
    !(p:num).
        (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
         (EVEN:num->bool) (p:num)) =
        (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [5]
    proof
      let p be num;
      !(n:num).
          (EVEN:num->bool) (n:num)
          ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
               (EVEN:num->bool) (p:num)) =
              (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [6]
      proof
        let n be num;
        (EVEN:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [7]
        proof
          assume (EVEN:num->bool) (p:num) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,8;
        ~(EVEN:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [9]
        proof
          assume ~(EVEN:num->bool) (p:num) [10];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,10;
        (ODD:num->bool) (p:num)
        ==> (EVEN:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD)),4,7,11;
      !(n:num).
          (ODD:num->bool) (n:num)
          ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
               (EVEN:num->bool) (p:num)) =
              (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [12]
      proof
        let n be num;
        (EVEN:num->bool) (p:num)
        ==> ~(EVEN:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [13]
        proof
          assume (EVEN:num->bool) (p:num) [14];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,14;
        (EVEN:num->bool) (p:num)
        ==> (ODD:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,13;
        ~(EVEN:num->bool) (p:num)
        ==> ~(EVEN:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [16]
        proof
          assume ~(EVEN:num->bool) (p:num) [17];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,17;
        (ODD:num->bool) (p:num)
        ==> (ODD:num->bool) (n:num)
        ==> (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) =
             (EVEN:num->bool) (p:num)) =
            (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (p:num)) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,16;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD)),4,15,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD)),4,6,12;
    !(n:num).
        (((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)) =
         (EVEN:num->bool) (n:num)) =
        (~(EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; EVEN_ADD; EVEN]),4,19;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVEN_EXP = Miz3_inline.prove
 (`!m n. EVEN(m EXP n) <=> EVEN(m) /\ ~(n = 0)`,
  ("@binding:arith.ml:759:4:EVEN_EXP:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) ((m:num) EXP (n:num)) =
    ((EVEN:num->bool) (m:num) /\ ~((n:num) = 0)) [1]
proof
  let m be num;
  (EVEN:num->bool) ((m:num) EXP 0) =
  ((EVEN:num->bool) (m:num) /\ ~(0 = 0)) [2]
    by ASM_REWRITE_TAC [EVEN; EXP; ONE; EVEN_MULT; NOT_SUC];
  !(n:num).
      (EVEN:num->bool) ((m:num) EXP (n:num)) =
      ((EVEN:num->bool) (m:num) /\ ~((n:num) = 0))
      ==> (EVEN:num->bool) ((m:num) EXP (SUC:num->num) (n:num)) =
          ((EVEN:num->bool) (m:num) /\ ~((SUC:num->num) (n:num) = 0)) [3]
  proof
    let n be num;
    assume (EVEN:num->bool) ((m:num) EXP (n:num)) =
           ((EVEN:num->bool) (m:num) /\ ~((n:num) = 0)) [4];
    ((EVEN:num->bool) (m:num) \/
     (EVEN:num->bool) (m:num) /\ ~((n:num) = 0)) =
    (EVEN:num->bool) (m:num) [5]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ITAUT),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EVEN; EXP; ONE; EVEN_MULT; NOT_SUC]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ODD_ADD = Miz3_inline.prove
 (`!m n. ODD(m + n) <=> ~(ODD m <=> ODD n)`,
  ("@binding:arith.ml:765:4:ODD_ADD:0", {miz|!(m:num) (n:num).
    (ODD:num->bool) ((m:num) + (n:num)) =
    ~((ODD:num->bool) (m:num) = (ODD:num->bool) (n:num)) [1]
proof
  let m n be num;
  ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) =
  ~(~(EVEN:num->bool) (m:num) = ~(EVEN:num->bool) (n:num)) [2]
    by CONV_TAC ITAUT;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_EVEN; EVEN_ADD]),2;
|miz}));;

let ODD_MULT = Miz3_inline.prove
 (`!m n. ODD(m * n) <=> ODD(m) /\ ODD(n)`,
  ("@binding:arith.ml:770:4:ODD_MULT:0", {miz|!(m:num) (n:num).
    (ODD:num->bool) ((m:num) * (n:num)) =
    ((ODD:num->bool) (m:num) /\ (ODD:num->bool) (n:num)) [1]
proof
  let m n be num;
  ~((EVEN:num->bool) (m:num) \/ (EVEN:num->bool) (n:num)) =
  (~(EVEN:num->bool) (m:num) /\ ~(EVEN:num->bool) (n:num)) [2]
    by CONV_TAC ITAUT;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_EVEN; EVEN_MULT]),2;
|miz}));;

let ODD_EXP = Miz3_inline.prove
 (`!m n. ODD(m EXP n) <=> ODD(m) \/ (n = 0)`,
  ("@binding:arith.ml:775:4:ODD_EXP:0", {miz|!(m:num) (n:num).
    (ODD:num->bool) ((m:num) EXP (n:num)) =
    ((ODD:num->bool) (m:num) \/ (n:num) = 0) [1]
proof
  let m be num;
  (ODD:num->bool) ((m:num) EXP 0) = ((ODD:num->bool) (m:num) \/ 0 = 0) [2]
    by ASM_REWRITE_TAC [ODD; EXP; ONE; ODD_MULT; NOT_SUC];
  !(n:num).
      (ODD:num->bool) ((m:num) EXP (n:num)) =
      ((ODD:num->bool) (m:num) \/ (n:num) = 0)
      ==> (ODD:num->bool) ((m:num) EXP (SUC:num->num) (n:num)) =
          ((ODD:num->bool) (m:num) \/ (SUC:num->num) (n:num) = 0) [3]
  proof
    let n be num;
    assume (ODD:num->bool) ((m:num) EXP (n:num)) =
           ((ODD:num->bool) (m:num) \/ (n:num) = 0) [4];
    ((ODD:num->bool) (m:num) /\
     ((ODD:num->bool) (m:num) \/ (n:num) = 0)) =
    (ODD:num->bool) (m:num) [5]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ITAUT),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ODD; EXP; ONE; ODD_MULT; NOT_SUC]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EVEN_DOUBLE = Miz3_inline.prove
 (`!n. EVEN(2 * n)`,
  ("@binding:arith.ml:781:4:EVEN_DOUBLE:0", {miz|!(n:num). (EVEN:num->bool) (2 * (n:num)) [1]
proof
  let n be num;
  (EVEN:num->bool) ((SUC:num->num) (0 + 0) + (SUC:num->num) (0 + 0)) [2]
    by REWRITE_TAC [EVEN; EVEN_ADD];
  (EVEN:num->bool) 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [BIT0_THM; BIT1_THM]),2;
  (EVEN:num->bool) 2 \/ (EVEN:num->bool) (n:num) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISJ1_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN_MULT]),4;
|miz}));;

let ODD_DOUBLE = Miz3_inline.prove
 (`!n. ODD(SUC(2 * n))`,
  ("@binding:arith.ml:786:4:ODD_DOUBLE:0", {miz|!(n:num). (ODD:num->bool) ((SUC:num->num) (2 * (n:num))) [1]
proof
  !(n:num). ~(ODD:num->bool) (2 * (n:num)) [2]
    by REWRITE_TAC [NOT_ODD; EVEN_DOUBLE];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ODD]),2;
|miz}));;

let EVEN_EXISTS_LEMMA = Miz3_inline.prove
 (`!n. (EVEN n ==> ?m. n = 2 * m) /\
       (~EVEN n ==> ?m. n = SUC(2 * m))`,
  ("@binding:arith.ml:790:4:EVEN_EXISTS_LEMMA:0", {miz|!(n:num).
    ((EVEN:num->bool) (n:num) ==> (?(m:num). (n:num) = 2 * (m:num))) /\
    (~(EVEN:num->bool) (n:num)
     ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num)))) [1]
proof
  0 = 2 * 0 [2] by REWRITE_TAC [MULT_CLAUSES];
  ?(m:num). 0 = 2 * (m:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),2;
  ((EVEN:num->bool) 0 ==> (?(m:num). 0 = 2 * (m:num))) /\
  (~(EVEN:num->bool) 0
   ==> (?(m:num). 0 = (SUC:num->num) (2 * (m:num)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN]),3;
  !(n:num).
      ((EVEN:num->bool) (n:num) ==> (?(m:num). (n:num) = 2 * (m:num))) /\
      (~(EVEN:num->bool) (n:num)
       ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num))))
      ==> ((EVEN:num->bool) ((SUC:num->num) (n:num))
           ==> (?(m:num). (SUC:num->num) (n:num) = 2 * (m:num))) /\
          (~(EVEN:num->bool) ((SUC:num->num) (n:num))
           ==> (?(m:num).
                    (SUC:num->num) (n:num) =
                    (SUC:num->num) (2 * (m:num)))) [5]
  proof
    let n be num;
    assume ((EVEN:num->bool) (n:num)
            ==> (?(m:num). (n:num) = 2 * (m:num))) /\
           (~(EVEN:num->bool) (n:num)
            ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num)))) [6];
    (~(EVEN:num->bool) (n:num)
     ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num))))
    ==> ((EVEN:num->bool) (n:num)
         ==> (?(m:num). (n:num) = 2 * (m:num)))
    ==> (~(EVEN:num->bool) (n:num)
         ==> (?(m:num). (SUC:num->num) (n:num) = 2 * (m:num))) /\
        ((EVEN:num->bool) (n:num)
         ==> (?(m:num).
                  (SUC:num->num) (n:num) = (SUC:num->num) (2 * (m:num)))) [7]
    proof
      assume ~(EVEN:num->bool) (n:num)
             ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num))) [8];
      assume (EVEN:num->bool) (n:num)
             ==> (?(m:num). (n:num) = 2 * (m:num)) [9];
      !(m:num).
          (n:num) = (SUC:num->num) (2 * (m:num))
          ==> (?(m':num). (SUC:num->num) (n:num) = 2 * (m':num)) [10]
      proof
        let m be num;
        assume (n:num) = (SUC:num->num) (2 * (m:num)) [11];
        (SUC:num->num) ((SUC:num->num) ((m:num) + (m:num))) =
        (SUC:num->num) (m:num) + (SUC:num->num) (m:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),9,8,11;
        (SUC:num->num) ((SUC:num->num) (2 * (m:num))) =
        2 * (SUC:num->num) (m:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_2]),9,8,11,12;
        (SUC:num->num) (n:num) = 2 * (SUC:num->num) (m:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,11,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC m")),9,8,11,14;
      ~(EVEN:num->bool) (n:num)
      ==> (?(m:num). (SUC:num->num) (n:num) = 2 * (m:num)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN (X_CHOOSE_TAC (parse_term "m:num")))),9,8,10;
      !(m:num).
          (n:num) = 2 * (m:num)
          ==> (?(m':num).
                   (SUC:num->num) (n:num) =
                   (SUC:num->num) (2 * (m':num))) [16]
      proof
        let m be num;
        assume (n:num) = 2 * (m:num) [17];
        (SUC:num->num) (n:num) = (SUC:num->num) (2 * (m:num)) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),9,8,17,18;
      (EVEN:num->bool) (n:num)
      ==> (?(m:num).
               (SUC:num->num) (n:num) = (SUC:num->num) (2 * (m:num))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN (X_CHOOSE_TAC (parse_term "m:num")))),9,8,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),9,8,15,19;
    (~(EVEN:num->bool) (n:num)
     ==> (?(m:num). (SUC:num->num) (n:num) = 2 * (m:num))) /\
    ((EVEN:num->bool) (n:num)
     ==> (?(m:num).
              (SUC:num->num) (n:num) = (SUC:num->num) (2 * (m:num)))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EVEN]),6,20;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

let EVEN_EXISTS = Miz3_inline.prove
 (`!n. EVEN n <=> ?m. n = 2 * m`,
  ("@binding:arith.ml:801:4:EVEN_EXISTS:0", {miz|!(n:num). (EVEN:num->bool) (n:num) = (?(m:num). (n:num) = 2 * (m:num)) [1]
proof
  let n be num;
  (EVEN:num->bool) (n:num) ==> (?(m:num). (n:num) = 2 * (m:num)) [2]
  proof
    assume (EVEN:num->bool) (n:num) [3];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL EVEN_EXISTS_LEMMA))),3,3;
  (?(m:num). (n:num) = 2 * (m:num)) ==> (EVEN:num->bool) (n:num) [4]
  proof
    assume ?(m:num). (n:num) = 2 * (m:num) [5];
    !(m:num). (EVEN:num->bool) (2 * (m:num)) [6]
    proof
      let m be num;
    qed by REWRITE_TAC [EVEN_DOUBLE];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (CHOOSE_THEN SUBST1_TAC)),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
|miz}));;

let ODD_EXISTS = Miz3_inline.prove
 (`!n. ODD n <=> ?m. n = SUC(2 * m)`,
  ("@binding:arith.ml:807:4:ODD_EXISTS:0", {miz|!(n:num).
    (ODD:num->bool) (n:num) =
    (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num))) [1]
proof
  let n be num;
  (ODD:num->bool) (n:num)
  ==> (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num))) [2]
  proof
    assume (ODD:num->bool) (n:num) [3];
    ~(EVEN:num->bool) (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_EVEN]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL EVEN_EXISTS_LEMMA))),3,4;
  (?(m:num). (n:num) = (SUC:num->num) (2 * (m:num)))
  ==> (ODD:num->bool) (n:num) [5]
  proof
    assume ?(m:num). (n:num) = (SUC:num->num) (2 * (m:num)) [6];
    !(m:num). (ODD:num->bool) ((SUC:num->num) (2 * (m:num))) [7]
    proof
      let m be num;
    qed by REWRITE_TAC [ODD_DOUBLE];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (CHOOSE_THEN SUBST1_TAC)),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
|miz}));;

let EVEN_ODD_DECOMPOSITION = Miz3_inline.prove
 (`!n. (?k m. ODD m /\ (n = 2 EXP k * m)) <=> ~(n = 0)`,
  ("@binding:arith.ml:814:4:EVEN_ODD_DECOMPOSITION:0", {miz|!(n:num).
    (?(k:num) (m:num).
         (ODD:num->bool) (m:num) /\ (n:num) = 2 EXP (k:num) * (m:num)) =
    ~((n:num) = 0) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (?(k:num) (m':num).
                    (ODD:num->bool) (m':num) /\
                    (m:num) = 2 EXP (k:num) * (m':num)) =
               ~((m:num) = 0))
      ==> (?(k:num) (m:num).
               (ODD:num->bool) (m:num) /\
               (n:num) = 2 EXP (k:num) * (m:num)) =
          ~((n:num) = 0) [2]
  proof
    let n be num;
    assume !(m:num).
               (m:num) < (n:num)
               ==> (?(k:num) (m':num).
                        (ODD:num->bool) (m':num) /\
                        (m:num) = 2 EXP (k:num) * (m':num)) =
                   ~((m:num) = 0) [3];
    (EVEN:num->bool) (n:num)
    ==> (?(k:num) (m:num).
             (ODD:num->bool) (m:num) /\
             (n:num) = 2 EXP (k:num) * (m:num)) =
        ~((n:num) = 0) [4]
    proof
      assume (EVEN:num->bool) (n:num) [5];
      !(m:num).
          (!(m':num).
               (m':num) < 2 * (m:num)
               ==> (?(k:num) (m'':num).
                        (ODD:num->bool) (m'':num) /\
                        (m':num) = 2 EXP (k:num) * (m'':num)) =
                   ~((m':num) = 0))
          ==> (?(k:num) (m':num).
                   (ODD:num->bool) (m':num) /\
                   2 * (m:num) = 2 EXP (k:num) * (m':num)) =
              ~(2 * (m:num) = 0) [6]
      proof
        let m be num;
        assume !(m':num).
                   (m':num) < 2 * (m:num)
                   ==> (?(k:num) (m'':num).
                            (ODD:num->bool) (m'':num) /\
                            (m':num) = 2 EXP (k:num) * (m'':num)) =
                       ~((m':num) = 0) [7];
        (m:num) = 0
        ==> ((m:num) < 2 * (m:num)
             ==> (?(k:num) (m'':num).
                      (ODD:num->bool) (m'':num) /\
                      (m:num) = 2 EXP (k:num) * (m'':num)) =
                 ~((m:num) = 0))
        ==> (?(k:num) (m':num).
                 (ODD:num->bool) (m':num) /\
                 2 * (m:num) = 2 EXP (k:num) * (m':num)) =
            ~(2 * (m:num) = 0) [8]
        proof
          assume (m:num) = 0 [9];
          ~(?(m':num). (ODD:num->bool) (m':num) /\ (m':num) = 0) [10]
            by MIZ3_HOL_CONTEXT [""] (MESON_TAC [ODD]),9;
          ~(?(k:num) (m':num).
                (ODD:num->bool) (m':num) /\
                2 EXP (k:num) * (m':num) = 0) [11]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_EQ_0; MULT_EQ_0; TWO; NOT_SUC]),9,10;
          ~(?(k:num) (m':num).
                (ODD:num->bool) (m':num) /\
                0 = 2 EXP (k:num) * (m':num)) [12]
            by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),9,11;
          (0 < 2 * 0
           ==> ~(?(k:num) (m'':num).
                     (ODD:num->bool) (m'':num) /\
                     0 = 2 EXP (k:num) * (m'':num)))
          ==> ~(?(k:num) (m':num).
                    (ODD:num->bool) (m':num) /\
                    2 * 0 = 2 EXP (k:num) * (m':num)) [13]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_CLAUSES; LT]),9,12;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_EQ_0]),9,13;
        ~((m:num) = 0)
        ==> ((m:num) < 2 * (m:num)
             ==> (?(k:num) (m'':num).
                      (ODD:num->bool) (m'':num) /\
                      (m:num) = 2 EXP (k:num) * (m'':num)) =
                 ~((m:num) = 0))
        ==> (?(k:num) (m':num).
                 (ODD:num->bool) (m':num) /\
                 2 * (m:num) = 2 EXP (k:num) * (m':num)) =
            ~(2 * (m:num) = 0) [14]
        proof
          assume ~((m:num) = 0) [15];
          1 * (m:num) < 2 * (m:num) [16]
            by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LT_MULT_RCANCEL; TWO; LT]),15;
          (m:num) < 2 * (m:num) [17]
            by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))]),15,16;
          !(p:num).
              (?(k:num).
                   (ODD:num->bool) (p:num) /\
                   (m:num) = 2 EXP (k:num) * (p:num))
              ==> (?(k:num).
                       (ODD:num->bool) (p:num) /\
                       2 * (m:num) = 2 EXP (k:num) * (p:num)) [18]
          proof
            let p be num;
            !(k:num).
                (m:num) = 2 EXP (k:num) * (p:num)
                ==> (ODD:num->bool) (p:num)
                ==> (?(k':num).
                         (ODD:num->bool) (p:num) /\
                         2 * (m:num) = 2 EXP (k':num) * (p:num)) [19]
            proof
              let k be num;
              assume (m:num) = 2 EXP (k:num) * (p:num) [20];
              assume (ODD:num->bool) (p:num) [21];
              (ODD:num->bool) (p:num) /\
              2 * (m:num) = 2 EXP (SUC:num->num) (k:num) * (p:num) [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EXP; MULT_ASSOC]),15,21,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC k")),15,21,20,22;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),15,19;
          !(m'':num).
              (?(k:num).
                   (ODD:num->bool) (m'':num) /\
                   (m:num) = 2 EXP (k:num) * (m'':num))
              ==> (?(k:num).
                       (ODD:num->bool) (m'':num) /\
                       2 * (m:num) = 2 EXP (k:num) * (m'':num)) [23]
            by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),15,18;
          (?(m'':num) (k:num).
               (ODD:num->bool) (m'':num) /\
               (m:num) = 2 EXP (k:num) * (m'':num))
          ==> (?(m':num) (k:num).
                   (ODD:num->bool) (m':num) /\
                   2 * (m:num) = 2 EXP (k:num) * (m':num)) [24]
            by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),15,23;
          (?(k:num) (m'':num).
               (ODD:num->bool) (m'':num) /\
               (m:num) = 2 EXP (k:num) * (m'':num))
          ==> (?(k:num) (m':num).
                   (ODD:num->bool) (m':num) /\
                   2 * (m:num) = 2 EXP (k:num) * (m':num)) [25]
            by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),15,24;
          (?(k:num) (m'':num).
               (ODD:num->bool) (m'':num) /\
               (m:num) = (SUC:num->num) 1 EXP (k:num) * (m'':num))
          ==> (?(k:num) (m':num).
                   (ODD:num->bool) (m':num) /\
                   (SUC:num->num) 1 * (m:num) =
                   (SUC:num->num) 1 EXP (k:num) * (m':num)) [26]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM TWO]),15,25;
          (?(k:num) (m'':num).
               (ODD:num->bool) (m'':num) /\
               (m:num) = 2 EXP (k:num) * (m'':num))
          ==> (?(k:num) (m':num).
                   (ODD:num->bool) (m':num) /\
                   2 * (m:num) = 2 EXP (k:num) * (m':num)) =
              ~(2 = 0) [27]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TWO; NOT_SUC]),15,26;
          ((m:num) < 2 * (m:num)
           ==> (?(k:num) (m'':num).
                    (ODD:num->bool) (m'':num) /\
                    (m:num) = 2 EXP (k:num) * (m'':num)))
          ==> (?(k:num) (m':num).
                   (ODD:num->bool) (m':num) /\
                   2 * (m:num) = 2 EXP (k:num) * (m':num)) =
              ~(2 = 0) [28]
            by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),15,17,27;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_EQ_0]),15,28;
        ((m:num) < 2 * (m:num)
         ==> (?(k:num) (m'':num).
                  (ODD:num->bool) (m'':num) /\
                  (m:num) = 2 EXP (k:num) * (m'':num)) =
             ~((m:num) = 0))
        ==> (?(k:num) (m':num).
                 (ODD:num->bool) (m':num) /\
                 2 * (m:num) = 2 EXP (k:num) * (m':num)) =
            ~(2 * (m:num) = 0) [29]
          by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),8,14;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),7,29;
      (?(m:num). (n:num) = 2 * (m:num))
      ==> (?(k:num) (m:num).
               (ODD:num->bool) (m:num) /\
               (n:num) = 2 EXP (k:num) * (m:num)) =
          ~((n:num) = 0) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC)),3,6;
      (?(k:num) (m:num).
           (ODD:num->bool) (m:num) /\ (n:num) = 2 EXP (k:num) * (m:num)) =
      ~((n:num) = 0) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS]))),3,5,30;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,5,31;
    (ODD:num->bool) (n:num)
    ==> (?(k:num) (m:num).
             (ODD:num->bool) (m:num) /\
             (n:num) = 2 EXP (k:num) * (m:num)) =
        ~((n:num) = 0) [32]
    proof
      assume (ODD:num->bool) (n:num) [33];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ODD; EXP; MULT_CLAUSES]),3,33;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD)),3,4,32;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cutoff subtraction, also defined recursively. (Not the HOL88 defn.)       *)
(* ------------------------------------------------------------------------- *)

let SUB = new_recursive_definition num_RECURSION
 `(!m. m - 0 = m) /\
  (!m n. m - (SUC n) = PRE(m - n))`;;

let SUB_0 = Miz3_inline.prove
 (`!m. (0 - m = 0) /\ (m - 0 = m)`,
  ("@binding:arith.ml:845:4:SUB_0:0", {miz|!(m:num). 0 - (m:num) = 0 /\ (m:num) - 0 = (m:num) [1]
proof
  0 - 0 = 0 [2] by ASM_REWRITE_TAC [SUB; PRE];
  !(m:num). 0 - (m:num) = 0 ==> 0 - (SUC:num->num) (m:num) = 0 [3]
  proof
    let m be num;
    assume 0 - (m:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUB; PRE]),4;
  !(m:num). 0 - (m:num) = 0 [5]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUB]),5;
|miz}));;

let SUB_PRESUC = Miz3_inline.prove
 (`!m n. PRE(SUC m - n) = m - n`,
  ("@binding:arith.ml:849:4:SUB_PRESUC:0", {miz|!(m:num) (n:num).
    (PRE:num->num) ((SUC:num->num) (m:num) - (n:num)) =
    (m:num) - (n:num) [1]
proof
  let m be num;
  (PRE:num->num) ((SUC:num->num) (m:num) - 0) = (m:num) - 0 [2]
    by ASM_REWRITE_TAC [SUB; PRE];
  !(n:num).
      (PRE:num->num) ((SUC:num->num) (m:num) - (n:num)) =
      (m:num) - (n:num)
      ==> (PRE:num->num)
          ((SUC:num->num) (m:num) - (SUC:num->num) (n:num)) =
          (m:num) - (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (PRE:num->num) ((SUC:num->num) (m:num) - (n:num)) =
           (m:num) - (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUB; PRE]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let SUB_SUC = Miz3_inline.prove
 (`!m n. SUC m - SUC n = m - n`,
  ("@binding:arith.ml:853:4:SUB_SUC:0", {miz|!(m:num) (n:num).
    (SUC:num->num) (m:num) - (SUC:num->num) (n:num) = (m:num) - (n:num) [1]
proof
  (SUC:num->num) 0 - (SUC:num->num) 0 = 0 - 0 [2]
    by ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC];
  !(n:num).
      (SUC:num->num) 0 - (SUC:num->num) (n:num) = 0 - (n:num)
      ==> (SUC:num->num) 0 - (SUC:num->num) ((SUC:num->num) (n:num)) =
          0 - (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (SUC:num->num) 0 - (SUC:num->num) (n:num) = 0 - (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC]),4;
  !(m:num).
      (!(n:num).
           (SUC:num->num) (m:num) - (SUC:num->num) (n:num) =
           (m:num) - (n:num))
      ==> (SUC:num->num) ((SUC:num->num) (m:num)) - (SUC:num->num) 0 =
          (SUC:num->num) (m:num) - 0 [5]
  proof
    let m be num;
    assume !(n:num).
               (SUC:num->num) (m:num) - (SUC:num->num) (n:num) =
               (m:num) - (n:num) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC]),6;
  !(m:num) (n:num).
      (SUC:num->num) ((SUC:num->num) (m:num)) - (SUC:num->num) (n:num) =
      (SUC:num->num) (m:num) - (n:num)
      ==> (!(n':num).
               (SUC:num->num) (m:num) - (SUC:num->num) (n':num) =
               (m:num) - (n':num))
      ==> (SUC:num->num) ((SUC:num->num) (m:num)) -
          (SUC:num->num) ((SUC:num->num) (n:num)) =
          (SUC:num->num) (m:num) - (SUC:num->num) (n:num) [7]
  proof
    let m n be num;
    assume (SUC:num->num) ((SUC:num->num) (m:num)) -
           (SUC:num->num) (n:num) =
           (SUC:num->num) (m:num) - (n:num) [8];
    assume !(n:num).
               (SUC:num->num) (m:num) - (SUC:num->num) (n:num) =
               (m:num) - (n:num) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC]),9,8;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,5,7;
|miz}));;

let SUB_REFL = Miz3_inline.prove
 (`!n. n - n = 0`,
  ("@binding:arith.ml:857:4:SUB_REFL:0", {miz|!(n:num). (n:num) - (n:num) = 0 [1]
proof
  0 - 0 = 0 [2] by ASM_REWRITE_TAC [SUB_SUC; SUB_0];
  !(n:num).
      (n:num) - (n:num) = 0
      ==> (SUC:num->num) (n:num) - (SUC:num->num) (n:num) = 0 [3]
  proof
    let n be num;
    assume (n:num) - (n:num) = 0 [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUB_SUC; SUB_0]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_SUB = Miz3_inline.prove
 (`!m n. (m + n) - n = m`,
  ("@binding:arith.ml:861:4:ADD_SUB:0", {miz|!(m:num) (n:num). ((m:num) + (n:num)) - (n:num) = (m:num) [1]
proof
  let m be num;
  ((m:num) + 0) - 0 = (m:num) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_SUC; SUB_0];
  !(n:num).
      ((m:num) + (n:num)) - (n:num) = (m:num)
      ==> ((m:num) + (SUC:num->num) (n:num)) - (SUC:num->num) (n:num) =
          (m:num) [3]
  proof
    let n be num;
    assume ((m:num) + (n:num)) - (n:num) = (m:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUB_SUC; SUB_0]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let ADD_SUB2 = Miz3_inline.prove
 (`!m n. (m + n) - m = n`,
  ("@binding:arith.ml:865:4:ADD_SUB2:0", {miz|!(m:num) (n:num). ((m:num) + (n:num)) - (m:num) = (n:num) [1]
proof
  !(m:num) (n:num). ((n:num) + (m:num)) - (m:num) = (n:num) [2]
    by MATCH_ACCEPT_TAC ADD_SUB;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let SUB_EQ_0 = Miz3_inline.prove
 (`!m n. (m - n = 0) <=> m <= n`,
  ("@binding:arith.ml:869:4:SUB_EQ_0:0", {miz|!(m:num) (n:num). ((m:num) - (n:num) = 0) = ((m:num) <= (n:num)) [1]
proof
  0 <= 0 [2] by REWRITE_TAC [LE; LE_0];
  (0 - 0 = 0) = (0 <= 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [SUB_SUC; LE_SUC; SUB_0]),2;
  !(n:num).
      (0 - (n:num) = 0) = (0 <= (n:num))
      ==> (0 - (SUC:num->num) (n:num) = 0) =
          (0 <= (SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume (0 - (n:num) = 0) = (0 <= (n:num)) [5];
    0 <= (SUC:num->num) (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LE_0]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUB_SUC; LE_SUC; SUB_0]),5,6;
  !(m:num).
      (!(n:num). ((m:num) - (n:num) = 0) = ((m:num) <= (n:num)))
      ==> ((SUC:num->num) (m:num) - 0 = 0) =
          ((SUC:num->num) (m:num) <= 0) [7]
  proof
    let m be num;
    assume !(n:num). ((m:num) - (n:num) = 0) = ((m:num) <= (n:num)) [8];
    ((SUC:num->num) (m:num) = 0) = ((SUC:num->num) (m:num) <= 0) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE; LE_0]),8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUB_SUC; LE_SUC; SUB_0]),8,9;
  !(m:num) (n:num).
      ((SUC:num->num) (m:num) - (n:num) = 0) =
      ((SUC:num->num) (m:num) <= (n:num))
      ==> (!(n':num). ((m:num) - (n':num) = 0) = ((m:num) <= (n':num)))
      ==> ((SUC:num->num) (m:num) - (SUC:num->num) (n:num) = 0) =
          ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) [10]
  proof
    let m n be num;
    assume ((SUC:num->num) (m:num) - (n:num) = 0) =
           ((SUC:num->num) (m:num) <= (n:num)) [11];
    assume !(n:num). ((m:num) - (n:num) = 0) = ((m:num) <= (n:num)) [12];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SUB_SUC; LE_SUC; SUB_0]),12,11;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),3,4,7,10;
|miz}));;

let ADD_SUBR2 = Miz3_inline.prove
 (`!m n. m - (m + n) = 0`,
  ("@binding:arith.ml:874:4:ADD_SUBR2:0", {miz|!(m:num) (n:num). (m:num) - ((m:num) + (n:num)) = 0 [1] by REWRITE_TAC [SUB_EQ_0; LE_ADD];
|miz}));;

let ADD_SUBR = Miz3_inline.prove
 (`!m n. n - (m + n) = 0`,
  ("@binding:arith.ml:878:4:ADD_SUBR:0", {miz|!(m:num) (n:num). (n:num) - ((m:num) + (n:num)) = 0 [1]
proof
  !(m:num) (n:num). (n:num) - ((n:num) + (m:num)) = 0 [2]
    by MATCH_ACCEPT_TAC ADD_SUBR2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let SUB_ADD = Miz3_inline.prove
 (`!m n. n <= m ==> ((m - n) + n = m)`,
  ("@binding:arith.ml:882:4:SUB_ADD:0", {miz|!(m:num) (n:num).
    (n:num) <= (m:num) ==> (m:num) - (n:num) + (n:num) = (m:num) [1]
proof
  !(d:num) (n:num) (m:num).
      (m:num) = (n:num) + (d:num)
      ==> (m:num) - (n:num) + (n:num) = (m:num) [2]
  proof
    let d n m be num;
    assume (m:num) = (n:num) + (d:num) [3];
    (d:num) + (n:num) = (n:num) + (d:num) [4]
      by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC ADD_SYM),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ONCE_REWRITE_RULE [ADD_SYM] ADD_SUB]),3,4;
  !(m:num) (n:num).
      (?(d:num). (m:num) = (n:num) + (d:num))
      ==> (m:num) - (n:num) + (n:num) = (m:num) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),5;
|miz}));;

let SUB_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) - (m + p) = n - p`,
  ("@binding:arith.ml:888:4:SUB_ADD_LCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (n:num)) - ((m:num) + (p:num)) = (n:num) - (p:num) [1]
proof
  !(n:num) (p:num). (0 + (n:num)) - (0 + (p:num)) = (n:num) - (p:num) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_0; SUB_SUC];
  !(m:num).
      (!(n:num) (p:num).
           ((m:num) + (n:num)) - ((m:num) + (p:num)) =
           (n:num) - (p:num))
      ==> (!(n:num) (p:num).
               ((SUC:num->num) (m:num) + (n:num)) -
               ((SUC:num->num) (m:num) + (p:num)) =
               (n:num) - (p:num)) [3]
  proof
    let m be num;
    assume !(n:num) (p:num).
               ((m:num) + (n:num)) - ((m:num) + (p:num)) =
               (n:num) - (p:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUB_0; SUB_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let SUB_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) - (n + p) = m - n`,
  ("@binding:arith.ml:892:4:SUB_ADD_RCANCEL:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (p:num)) - ((n:num) + (p:num)) = (m:num) - (n:num) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) + (m:num)) - ((p:num) + (n:num)) = (m:num) - (n:num) [2]
    by MATCH_ACCEPT_TAC SUB_ADD_LCANCEL;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),2;
|miz}));;

let LEFT_SUB_DISTRIB = Miz3_inline.prove
 (`!m n p. m * (n - p) = m * n - m * p`,
  ("@binding:arith.ml:896:4:LEFT_SUB_DISTRIB:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) * ((n:num) - (p:num)) =
    (m:num) * (n:num) - (m:num) * (p:num) [1]
proof
  !(n:num) (m:num) (p:num).
      (m:num) * ((n:num) - (p:num)) =
      (m:num) * (n:num) - (m:num) * (p:num) [2]
  proof
    let n m p be num;
    (n:num) <= (p:num)
    ==> (m:num) * (n:num) - (m:num) * (p:num) =
        (m:num) * ((n:num) - (p:num)) [3]
    proof
      assume (n:num) <= (p:num) [4];
      (m:num) * (n:num) - (m:num) * (p:num) = (m:num) * 0 [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; SUB_EQ_0; LE_MULT_LCANCEL]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [REWRITE_RULE [GSYM SUB_EQ_0] th])),4,5;
    (p:num) <= (n:num)
    ==> (m:num) * (n:num) - (m:num) * (p:num) =
        (m:num) * ((n:num) - (p:num)) [6]
    proof
      assume (p:num) <= (n:num) [7];
      !(d:num).
          (m:num) * ((p:num) + (d:num)) - (m:num) * (p:num) =
          (m:num) * (((p:num) + (d:num)) - (p:num)) [8]
      proof
        let d be num;
        ((m:num) * (p:num) + (m:num) * (d:num)) - (m:num) * (p:num) =
        (m:num) * (((p:num) + (d:num)) - (p:num)) [9]
          by REWRITE_TAC [ONCE_REWRITE_RULE [ADD_SYM] ADD_SUB];
      qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB]),9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS]))),7,8;
    (m:num) * (n:num) - (m:num) * (p:num) =
    (m:num) * ((n:num) - (p:num)) [10]
      by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPECL [parse_term "n:num"; parse_term "p:num"] LE_CASES)),3,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let RIGHT_SUB_DISTRIB = Miz3_inline.prove
 (`!m n p. (m - n) * p = m * p - n * p`,
  ("@binding:arith.ml:906:4:RIGHT_SUB_DISTRIB:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) - (n:num)) * (p:num) =
    (m:num) * (p:num) - (n:num) * (p:num) [1]
proof
  !(m:num) (n:num) (p:num).
      (p:num) * ((m:num) - (n:num)) =
      (p:num) * (m:num) - (p:num) * (n:num) [2]
    by MATCH_ACCEPT_TAC LEFT_SUB_DISTRIB;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),2;
|miz}));;

let SUC_SUB1 = Miz3_inline.prove
 (`!n. SUC n - 1 = n`,
  ("@binding:arith.ml:910:4:SUC_SUB1:0", {miz|!(n:num). (SUC:num->num) (n:num) - 1 = (n:num) [1] by REWRITE_TAC [ONE; SUB_SUC; SUB_0];
|miz}));;

let EVEN_SUB = Miz3_inline.prove
 (`!m n. EVEN(m - n) <=> m <= n \/ (EVEN(m) <=> EVEN(n))`,
  ("@binding:arith.ml:914:4:EVEN_SUB:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) ((m:num) - (n:num)) =
    ((m:num) <= (n:num) \/
     (EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) [1]
proof
  let m n be num;
  (m:num) <= (n:num)
  ==> (EVEN:num->bool) ((m:num) - (n:num)) =
      ((m:num) <= (n:num) \/
       (EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) [2]
  proof
    assume (m:num) <= (n:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SUB_EQ_0; EVEN]),3;
  ~((m:num) <= (n:num))
  ==> (EVEN:num->bool) ((m:num) - (n:num)) =
      ((m:num) <= (n:num) \/
       (EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) [4]
  proof
    assume ~((m:num) <= (n:num)) [5];
    (n:num) <= (m:num)
    ==> (EVEN:num->bool) ((m:num) - (n:num)) =
        ((m:num) <= (n:num) \/
         (EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) [6]
    proof
      assume (n:num) <= (m:num) [7];
      (EVEN:num->bool) ((m:num) - (n:num) + (n:num)) =
      (EVEN:num->bool) (m:num)
      ==> (EVEN:num->bool) ((m:num) - (n:num)) =
          (EVEN:num->bool) (m:num) =
          (EVEN:num->bool) (n:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [EVEN_ADD]),5,7;
      (EVEN:num->bool) ((m:num) - (n:num)) =
      (EVEN:num->bool) (m:num) =
      (EVEN:num->bool) (n:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (AP_TERM (parse_term "EVEN"))) (MATCH_MP SUB_ADD))),5,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,7,9;
    (EVEN:num->bool) ((m:num) - (n:num)) =
    ((m:num) <= (n:num) \/
     (EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES)),5,2,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m <= n:num")),2,4;
|miz}));;

let ODD_SUB = Miz3_inline.prove
 (`!m n. ODD(m - n) <=> n < m /\ ~(ODD m <=> ODD n)`,
  ("@binding:arith.ml:922:4:ODD_SUB:0", {miz|!(m:num) (n:num).
    (ODD:num->bool) ((m:num) - (n:num)) =
    ((n:num) < (m:num) /\
     ~((ODD:num->bool) (m:num) = (ODD:num->bool) (n:num))) [1]
proof
  !(m:num) (n:num).
      ((n:num) < (m:num) /\
       ~((EVEN:num->bool) (m:num) = (EVEN:num->bool) (n:num))) =
      ((n:num) < (m:num) /\
       ~(~(EVEN:num->bool) (m:num) = ~(EVEN:num->bool) (n:num))) [2]
    by CONV_TAC TAUT;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_EVEN; EVEN_SUB; DE_MORGAN_THM; NOT_LE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The factorial function.                                                   *)
(* ------------------------------------------------------------------------- *)

let FACT = new_recursive_definition num_RECURSION
  `(FACT 0 = 1) /\
   (!n. FACT (SUC n) = (SUC n) * FACT(n))`;;

let FACT_LT = Miz3_inline.prove
 (`!n. 0 < FACT n`,
  ("@binding:arith.ml:935:4:FACT_LT:0", {miz|!(n:num). 0 < (FACT:num->num) (n:num) [1]
proof
  0 < 1 [2] by REWRITE_TAC [ONE; LT_0];
  0 < (FACT:num->num) 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [FACT; LT_MULT]),2;
  !(n:num).
      0 < (FACT:num->num) (n:num)
      ==> 0 < (FACT:num->num) ((SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume 0 < (FACT:num->num) (n:num) [5];
    0 < (SUC:num->num) (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ONE; LT_0]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FACT; LT_MULT]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let FACT_LE = Miz3_inline.prove
 (`!n. 1 <= FACT n`,
  ("@binding:arith.ml:940:4:FACT_LE:0", {miz|!(n:num). 1 <= (FACT:num->num) (n:num) [1] by REWRITE_TAC [ONE; LE_SUC_LT; FACT_LT];
|miz}));;

let FACT_NZ = Miz3_inline.prove
 (`!n. ~(FACT n = 0)`,
  ("@binding:arith.ml:944:4:FACT_NZ:0", {miz|!(n:num). ~((FACT:num->num) (n:num) = 0) [1] by REWRITE_TAC [GSYM LT_NZ; FACT_LT];
|miz}));;

let FACT_MONO = Miz3_inline.prove
 (`!m n. m <= n ==> FACT m <= FACT n`,
  ("@binding:arith.ml:948:4:FACT_MONO:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (FACT:num->num) (m:num) <= (FACT:num->num) (n:num) [1]
proof
  let m n be num;
  !(d:num).
      (FACT:num->num) (m:num) <= (FACT:num->num) ((m:num) + (d:num)) [2]
  proof
    let d be num;
    (FACT:num->num) (m:num) <= (FACT:num->num) ((m:num) + 0) [3]
      by REWRITE_TAC [ADD_CLAUSES; LE_REFL];
    !(d:num).
        (FACT:num->num) (m:num) <= (FACT:num->num) ((m:num) + (d:num))
        ==> (FACT:num->num) (m:num) <=
            (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) [4]
    proof
      let d be num;
      assume (FACT:num->num) (m:num) <=
             (FACT:num->num) ((m:num) + (d:num)) [5];
      1 <= (SUC:num->num) ((m:num) + (d:num)) \/
      (FACT:num->num) ((m:num) + (d:num)) = 0 [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ONE; LE_SUC; LE_0]),5;
      1 * (FACT:num->num) ((m:num) + (d:num)) <=
      (SUC:num->num) ((m:num) + (d:num)) *
      (FACT:num->num) ((m:num) + (d:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),5,6;
      (FACT:num->num) ((m:num) + (d:num)) <=
      (SUC:num->num) ((m:num) + (d:num)) *
      (FACT:num->num) ((m:num) + (d:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))]),5,7;
      (FACT:num->num) (m:num) <= (FACT:num->num) ((m:num) + (d:num)) /\
      (FACT:num->num) ((m:num) + (d:num)) <=
      (SUC:num->num) ((m:num) + (d:num)) *
      (FACT:num->num) ((m:num) + (d:num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,8;
      ?(n:num).
          (FACT:num->num) (m:num) <= (n:num) /\
          (n:num) <=
          (SUC:num->num) ((m:num) + (d:num)) *
          (FACT:num->num) ((m:num) + (d:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "FACT(m + d)")),5,9;
      (FACT:num->num) (m:num) <=
      (SUC:num->num) ((m:num) + (d:num)) *
      (FACT:num->num) ((m:num) + (d:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LE_TRANS),5,10;
      (FACT:num->num) (m:num) <=
      (FACT:num->num) ((SUC:num->num) ((m:num) + (d:num))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT]),5,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; LE_REFL]),5,12;
    !(d:num).
        (FACT:num->num) (m:num) <= (FACT:num->num) ((m:num) + (d:num)) [13]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),13;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More complicated theorems about exponential.                              *)
(* ------------------------------------------------------------------------- *)

let EXP_LT_0 = Miz3_inline.prove
 (`!n x. 0 < x EXP n <=> ~(x = 0) \/ (n = 0)`,
  ("@binding:arith.ml:965:4:EXP_LT_0:0", {miz|!(n:num) (x:num).
    (0 < (x:num) EXP (n:num)) = (~((x:num) = 0) \/ (n:num) = 0) [1] by REWRITE_TAC [GSYM NOT_LE; LE; EXP_EQ_0; DE_MORGAN_THM];
|miz}));;

let LT_EXP = Miz3_inline.prove
 (`!x m n. x EXP m < x EXP n <=> 2 <= x /\ m < n \/
                                 (x = 0) /\ ~(m = 0) /\ (n = 0)`,
  ("@binding:arith.ml:969:4:LT_EXP:0", {miz|!(x:num) (m:num) (n:num).
    ((x:num) EXP (m:num) < (x:num) EXP (n:num)) =
    (2 <= (x:num) /\ (m:num) < (n:num) \/
     (x:num) = 0 /\ ~((m:num) = 0) /\ (n:num) = 0) [1]
proof
  let x m n be num;
  (x:num) = 0
  ==> ((x:num) EXP (m:num) < (x:num) EXP (n:num)) =
      (2 <= (x:num) /\ (m:num) < (n:num) \/
       (x:num) = 0 /\ ~((m:num) = 0) /\ (n:num) = 0) [2]
  proof
    assume (x:num) = 0 [3];
    (0 EXP 0 < 1) = ~(0 = 0) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXP; MULT_CLAUSES; NOT_SUC; LT_REFL; LT]),3;
    !(m:num).
        (0 EXP (m:num) < 1) = ~((m:num) = 0)
        ==> (0 EXP (SUC:num->num) (m:num) < 1) =
            ~((SUC:num->num) (m:num) = 0) [5]
    proof
      let m be num;
      assume (0 EXP (m:num) < 1) = ~((m:num) = 0) [6];
      0 < 1 [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ONE; LT_0]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES; NOT_SUC; LT_REFL; LT]),3,6,7;
    !(m:num). (0 EXP (m:num) < 1) = ~((m:num) = 0) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (0 EXP (m:num) < 1) = ~((m:num) = 0) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "m:num"), (parse_term "m:num"))),3,8;
    (0 EXP (m:num) < 0 EXP 0) = (~((m:num) = 0) /\ 0 = 0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; NOT_SUC; MULT_CLAUSES; LT]),3,9;
    !(n:num).
        (0 EXP (m:num) < 0 EXP (n:num)) =
        (~((m:num) = 0) /\ (n:num) = 0)
        ==> (0 EXP (m:num) < 0 EXP (SUC:num->num) (n:num)) =
            (~((m:num) = 0) /\ (SUC:num->num) (n:num) = 0) [11]
    proof
      let n be num;
      assume (0 EXP (m:num) < 0 EXP (n:num)) =
             (~((m:num) = 0) /\ (n:num) = 0) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EXP; NOT_SUC; MULT_CLAUSES; LT]),3,12;
    !(n:num).
        (0 EXP (m:num) < 0 EXP (n:num)) =
        (~((m:num) = 0) /\ (n:num) = 0) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,10,11;
    (0 EXP (m:num) < 0 EXP (n:num)) = (~((m:num) = 0) /\ (n:num) = 0) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),3,13;
    (0 EXP (m:num) < 0 EXP (n:num)) =
    (2 <= 0 /\ (m:num) < (n:num) \/ ~((m:num) = 0) /\ (n:num) = 0) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM NOT_LT; TWO; ONE; LT]),3,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,15;
  ~((x:num) = 0)
  ==> ((x:num) EXP (m:num) < (x:num) EXP (n:num)) =
      (2 <= (x:num) /\ (m:num) < (n:num) \/
       (x:num) = 0 /\ ~((m:num) = 0) /\ (n:num) = 0) [16]
  proof
    assume ~((x:num) = 0) [17];
    (x:num) = 1 ==> (x:num) EXP (n:num) <= (x:num) EXP (m:num) [18]
    proof
      assume (x:num) = 1 [19];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXP_ONE; LE_REFL]),17,19;
    (n:num) <= (m:num) ==> (x:num) EXP (n:num) <= (x:num) EXP (m:num) [20]
    proof
      assume (n:num) <= (m:num) [21];
      !(d:num). (x:num) EXP (n:num) <= (x:num) EXP ((n:num) + (d:num)) [22]
      proof
        let d be num;
        (x:num) EXP (n:num) <= (x:num) EXP ((n:num) + 0) [23]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; EXP; LE_REFL]),17,21;
        !(d:num).
            (x:num) EXP (n:num) <= (x:num) EXP ((n:num) + (d:num))
            ==> (x:num) EXP (n:num) <=
                (x:num) EXP ((n:num) + (SUC:num->num) (d:num)) [24]
        proof
          let d be num;
          assume (x:num) EXP (n:num) <= (x:num) EXP ((n:num) + (d:num)) [25];
          (x:num) EXP (n:num) <= 1 * (x:num) EXP ((n:num) + (d:num)) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),17,21,25;
          (x:num) < 1 ==> (x:num) = 0 [27]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ONE; LT]),21,25;
          ~(1 <= (x:num)) ==> ~ ~((x:num) = 0) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_LE]),21,25,27;
          ~((x:num) = 0) ==> 1 <= (x:num) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC CONTRAPOS_CONV),21,25,28;
          1 <= (x:num) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x = 0)")),17,21,25,29;
          1 <= (x:num) \/ (x:num) EXP ((n:num) + (d:num)) = 0 [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),17,21,25,30;
          1 * (x:num) EXP ((n:num) + (d:num)) <=
          (x:num) * (x:num) EXP ((n:num) + (d:num)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_MULT_RCANCEL]),17,21,25,31;
          (x:num) EXP (n:num) <= 1 * (x:num) EXP ((n:num) + (d:num)) /\
          1 * (x:num) EXP ((n:num) + (d:num)) <=
          (x:num) * (x:num) EXP ((n:num) + (d:num)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),17,21,25,26,32;
          ?(n':num).
              (x:num) EXP (n:num) <= (n':num) /\
              (n':num) <= (x:num) * (x:num) EXP ((n:num) + (d:num)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1 * x EXP (n + d)")),17,21,25,33;
          (x:num) EXP (n:num) <=
          (x:num) * (x:num) EXP ((n:num) + (d:num)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),17,21,25,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; EXP; LE_REFL]),17,21,25,35;
        !(d:num).
            (x:num) EXP (n:num) <= (x:num) EXP ((n:num) + (d:num)) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),17,21,23,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),17,21,36;
      (x:num) EXP (n:num) <= (x:num) EXP (m:num) [37] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),17,21,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; LE_REFL]),17,21,37;
    (x:num) = 1 \/ (n:num) <= (m:num)
    ==> (x:num) EXP (n:num) <= (x:num) EXP (m:num) [38]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),17,18,20;
    ((x:num) = (SUC:num->num) 0 \/ (x:num) = 0) \/ (n:num) <= (m:num)
    ==> (x:num) EXP (n:num) <= (x:num) EXP (m:num) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SYM ONE]),17,38;
    (x:num) < 2 \/ (n:num) <= (m:num)
    ==> (x:num) EXP (n:num) <= (x:num) EXP (m:num) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TWO; ONE; LT]),17,39;
    ~(2 <= (x:num) /\ (m:num) < (n:num))
    ==> ~((x:num) EXP (m:num) < (x:num) EXP (n:num)) [41]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LT; DE_MORGAN_THM; NOT_LE]),17,40;
    (x:num) EXP (m:num) < (x:num) EXP (n:num)
    ==> 2 <= (x:num) /\ (m:num) < (n:num) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),17,41;
    (m:num) < (n:num)
    ==> 2 <= (x:num)
    ==> (x:num) EXP (m:num) < (x:num) EXP (n:num) [43]
    proof
      assume (m:num) < (n:num) [44];
      assume 2 <= (x:num) [45];
      !(d:num).
          (x:num) EXP (m:num) <
          (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) [46]
      proof
        let d be num;
        (x:num) EXP (m:num) < 2 * (x:num) EXP (m:num) [47]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MULT_2; LT_ADD; EXP_LT_0]),17,45,44;
        2 * (x:num) EXP (m:num) <= (x:num) * (x:num) EXP (m:num) [48]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LE_MULT_RCANCEL]),17,45,44;
        (x:num) EXP (m:num) < 2 * (x:num) EXP (m:num) /\
        2 * (x:num) EXP (m:num) <= (x:num) * (x:num) EXP (m:num) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),17,45,44,47,48;
        ?(n:num).
            (x:num) EXP (m:num) < (n:num) /\
            (n:num) <= (x:num) * (x:num) EXP (m:num) [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "2 * x EXP m")),17,45,44,49;
        (x:num) EXP (m:num) < (x:num) * (x:num) EXP (m:num) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),17,45,44,50;
        (x:num) EXP (m:num) < (x:num) EXP ((m:num) + (SUC:num->num) 0) [52]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; EXP]),17,45,44,51;
        !(d:num).
            (x:num) EXP (m:num) <
            (x:num) EXP ((m:num) + (SUC:num->num) (d:num))
            ==> (x:num) EXP (m:num) <
                (x:num) EXP
                ((m:num) + (SUC:num->num) ((SUC:num->num) (d:num))) [53]
        proof
          let d be num;
          assume (x:num) EXP (m:num) <
                 (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) [54];
          (x:num) <= (x:num) * 1 [55]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [MULT_CLAUSES; LE_REFL]),17,45,44,54;
          (x:num) < 1 ==> (x:num) = 0 [56]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ONE; LT]),45,44,54;
          ~(1 <= (x:num)) ==> ~ ~((x:num) = 0) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_LE]),45,44,54,56;
          ~((x:num) = 0) ==> 1 <= (x:num) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),45,44,54,57;
          1 <= (x:num) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x = 0)")),17,45,44,54,58;
          (x:num) = 0 \/ 1 <= (x:num) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),17,45,44,54,59;
          (x:num) * 1 <= (x:num) * (x:num) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),17,45,44,54,60;
          (x:num) <= (x:num) * 1 /\ (x:num) * 1 <= (x:num) * (x:num) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),17,45,44,54,55,61;
          ?(n:num). (x:num) <= (n:num) /\ (n:num) <= (x:num) * (x:num) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x * 1")),17,45,44,54,62;
          (x:num) <= (x:num) * (x:num) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),17,45,44,54,63;
          (x:num) <= (x:num) * (x:num) \/
          (x:num) EXP ((m:num) + (d:num)) = 0 [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),17,45,44,54,64;
          (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) <=
          (x:num) * (x:num) * (x:num) EXP ((m:num) + (d:num)) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; EXP; MULT_ASSOC; LE_MULT_RCANCEL]),17,45,44,54,65;
          (x:num) EXP (m:num) <
          (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) /\
          (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) <=
          (x:num) * (x:num) * (x:num) EXP ((m:num) + (d:num)) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,45,44,54,66;
          ?(n:num).
              (x:num) EXP (m:num) < (n:num) /\
              (n:num) <=
              (x:num) * (x:num) * (x:num) EXP ((m:num) + (d:num)) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x EXP (m + SUC d)")),17,45,44,54,67;
          (x:num) EXP (m:num) <
          (x:num) * (x:num) * (x:num) EXP ((m:num) + (d:num)) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_TRANS),17,45,44,54,68;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; EXP]),17,45,44,54,69;
        !(d:num).
            (x:num) EXP (m:num) <
            (x:num) EXP ((m:num) + (SUC:num->num) (d:num)) [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),17,45,44,52,53;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),17,45,44,70;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LT_EXISTS]))),17,45,44,46;
    2 <= (x:num) /\ (m:num) < (n:num)
    ==> (x:num) EXP (m:num) < (x:num) EXP (n:num) [71]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),17,43;
    ((x:num) EXP (m:num) < (x:num) EXP (n:num)) =
    (2 <= (x:num) /\ (m:num) < (n:num)) [72]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),17,42,71;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),17,72;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = 0")),2,16;
|miz}));;

let LE_EXP = Miz3_inline.prove
 (`!x m n. x EXP m <= x EXP n <=>
           if x = 0 then (m = 0) ==> (n = 0)
           else (x = 1) \/ m <= n`,
  ("@binding:arith.ml:1017:4:LE_EXP:0", {miz|!(x:num) (m:num) (n:num).
    ((x:num) EXP (m:num) <= (x:num) EXP (n:num)) =
    (if (x:num) = 0
     then (m:num) = 0 ==> (n:num) = 0
     else (x:num) = 1 \/ (m:num) <= (n:num)) [1]
proof
  let x m n be num;
  (x:num) = 0
  ==> (((x:num) < 2 \/ ~((n:num) < (m:num))) /\
       (~(T:bool) \/ (n:num) = 0 \/ ~((m:num) = 0))) =
      ((m:num) = 0 ==> (n:num) = 0) [2]
  proof
    assume (x:num) = 0 [3];
    ((n:num) = 0 \/ ~((m:num) = 0)) = ((m:num) = 0 ==> (n:num) = 0) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC ((o) EQT_INTRO TAUT)),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [TWO; LT; ONE]),3,4;
  ~((x:num) = 0)
  ==> (((x:num) < 2 \/ ~((n:num) < (m:num))) /\
       (~(F:bool) \/ (n:num) = 0 \/ ~((m:num) = 0))) =
      ((x:num) = 1 \/ ~((n:num) < (m:num))) [5]
  proof
    assume ~((x:num) = 0) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [TWO; LT; ONE]),6;
  (((x:num) < 2 \/ ~((n:num) < (m:num))) /\
   (~((x:num) = 0) \/ (n:num) = 0 \/ ~((m:num) = 0))) =
  (if (x:num) = 0
   then (m:num) = 0 ==> (n:num) = 0
   else (x:num) = 1 \/ ~((n:num) < (m:num))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_LT; LT_EXP; DE_MORGAN_THM]),7;
|miz}));;

let EQ_EXP = Miz3_inline.prove
 (`!x m n. x EXP m = x EXP n <=>
           if x = 0 then (m = 0 <=> n = 0)
           else (x = 1) \/ m = n`,
  ("@binding:arith.ml:1025:4:EQ_EXP:0", {miz|!(x:num) (m:num) (n:num).
    ((x:num) EXP (m:num) = (x:num) EXP (n:num)) =
    (if (x:num) = 0
     then ((m:num) = 0) = (n:num) = 0
     else (x:num) = 1 \/ (m:num) = (n:num)) [1]
proof
  let x m n be num;
  (x:num) = 0
  ==> ((x:num) EXP (m:num) <= (x:num) EXP (n:num) /\
       (x:num) EXP (n:num) <= (x:num) EXP (m:num)) =
      ((m:num) = 0) =
      (n:num) =
      0 [2]
  proof
    assume (x:num) = 0 [3];
    (((m:num) <= 0 /\ 0 <= (m:num) ==> (n:num) <= 0 /\ 0 <= (n:num)) /\
     ((n:num) <= 0 /\ 0 <= (n:num) ==> (m:num) <= 0 /\ 0 <= (m:num))) =
    ((m:num) <= 0 /\ 0 <= (m:num)) =
    ((n:num) <= 0 /\ 0 <= (n:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),3;
    (((m:num) = 0 ==> (n:num) = 0) /\ ((n:num) = 0 ==> (m:num) = 0)) =
    ((m:num) = 0) =
    (n:num) =
    0 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_EXP]),3,5;
  ~((x:num) = 0)
  ==> ((x:num) EXP (m:num) <= (x:num) EXP (n:num) /\
       (x:num) EXP (n:num) <= (x:num) EXP (m:num)) =
      ((x:num) = 1 \/ (m:num) = (n:num)) [6]
  proof
    assume ~((x:num) = 0) [7];
    (((x:num) <= 1 /\ 1 <= (x:num) \/ (m:num) <= (n:num)) /\
     ((x:num) <= 1 /\ 1 <= (x:num) \/ (n:num) <= (m:num))) =
    ((x:num) <= 1 /\ 1 <= (x:num) \/
     (m:num) <= (n:num) /\ (n:num) <= (m:num)) [8]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),7;
    (((x:num) = 1 \/ (m:num) <= (n:num)) /\
     ((x:num) = 1 \/ (n:num) <= (m:num))) =
    ((x:num) = 1 \/ (m:num) = (n:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_EXP]),7,9;
  ((x:num) EXP (m:num) <= (x:num) EXP (n:num) /\
   (x:num) EXP (n:num) <= (x:num) EXP (m:num)) =
  (if (x:num) = 0
   then ((m:num) = 0) = (n:num) = 0
   else (x:num) = 1 \/ (m:num) = (n:num)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM LE_ANTISYM; LE_EXP]),10;
|miz}));;

let EXP_MONO_LE_IMP = Miz3_inline.prove
 (`!x y n. x <= y ==> x EXP n <= y EXP n`,
  ("@binding:arith.ml:1033:4:EXP_MONO_LE_IMP:0", {miz|!(x:num) (y:num) (n:num).
    (x:num) <= (y:num) ==> (x:num) EXP (n:num) <= (y:num) EXP (n:num) [1]
proof
  !(x:num) (y:num).
      (x:num) <= (y:num)
      ==> (!(n:num). (x:num) EXP (n:num) <= (y:num) EXP (n:num)) [2]
  proof
    let x y be num;
    assume (x:num) <= (y:num) [3];
    (x:num) EXP 0 <= (y:num) EXP 0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LE_MULT2; EXP; LE_REFL]),3;
    !(n:num).
        (x:num) EXP (n:num) <= (y:num) EXP (n:num)
        ==> (x:num) EXP (SUC:num->num) (n:num) <=
            (y:num) EXP (SUC:num->num) (n:num) [5]
    proof
      let n be num;
      assume (x:num) EXP (n:num) <= (y:num) EXP (n:num) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE_MULT2; EXP; LE_REFL]),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let EXP_MONO_LT_IMP = Miz3_inline.prove
 (`!x y n. x < y /\ ~(n = 0) ==> x EXP n < y EXP n`,
  ("@binding:arith.ml:1039:4:EXP_MONO_LT_IMP:0", {miz|!(x:num) (y:num) (n:num).
    (x:num) < (y:num) /\ ~((n:num) = 0)
    ==> (x:num) EXP (n:num) < (y:num) EXP (n:num) [1]
proof
  let x be num;
  let y be num;
  (x:num) < (y:num) /\ ~(0 = 0) ==> (x:num) EXP 0 < (y:num) EXP 0 [2]
    by REWRITE_TAC [NOT_SUC; EXP];
  !(n:num).
      ((x:num) < (y:num) /\ ~((n:num) = 0)
       ==> (x:num) EXP (n:num) < (y:num) EXP (n:num))
      ==> (x:num) < (y:num) /\ ~((SUC:num->num) (n:num) = 0)
      ==> (x:num) EXP (SUC:num->num) (n:num) <
          (y:num) EXP (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (x:num) < (y:num) /\ ~((n:num) = 0)
           ==> (x:num) EXP (n:num) < (y:num) EXP (n:num) [4];
    (x:num) < (y:num)
    ==> (x:num) * (x:num) EXP (n:num) < (y:num) * (y:num) EXP (n:num) [5]
    proof
      assume (x:num) < (y:num) [6];
      ~((y:num) = 0 /\ ~((n:num) = 0)) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [CONJUNCT1 LT]),4,6;
      (x:num) * (x:num) EXP (n:num) <= (x:num) * (y:num) EXP (n:num) /\
      (x:num) * (y:num) EXP (n:num) < (y:num) * (y:num) EXP (n:num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [LT_IMP_LE; LE_MULT_LCANCEL; LT_MULT_RCANCEL; EXP_MONO_LE_IMP; EXP_EQ_0]),4,6,7;
      ?(n':num).
          (x:num) * (x:num) EXP (n:num) <= (n':num) /\
          (n':num) < (y:num) * (y:num) EXP (n:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "x * y EXP n")),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LET_TRANS),4,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; EXP]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EXP_MONO_LE = Miz3_inline.prove
 (`!x y n. x EXP n <= y EXP n <=> x <= y \/ n = 0`,
  ("@binding:arith.ml:1047:4:EXP_MONO_LE:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) EXP (n:num) <= (y:num) EXP (n:num)) =
    ((x:num) <= (y:num) \/ (n:num) = 0) [1]
proof
  let x y n be num;
  (x:num) EXP (n:num) <= (y:num) EXP (n:num)
  ==> (x:num) <= (y:num) \/ (n:num) = 0 [2]
  proof
    assume (x:num) EXP (n:num) <= (y:num) EXP (n:num) [3];
    (x:num) <= (y:num) \/ (n:num) = 0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NOT_LE; EXP_MONO_LT_IMP]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EXP; LE_REFL; EXP_MONO_LE_IMP]),3,4;
  (x:num) <= (y:num) ==> (x:num) EXP (n:num) <= (y:num) EXP (n:num) [5]
  proof
    assume (x:num) <= (y:num) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [EXP; LE_REFL; EXP_MONO_LE_IMP]),6;
  (n:num) = 0 ==> (x:num) EXP (n:num) <= (y:num) EXP (n:num) [7]
  proof
    assume (n:num) = 0 [8];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [EXP; LE_REFL; EXP_MONO_LE_IMP]),8;
  (x:num) <= (y:num) \/ (n:num) = 0
  ==> (x:num) EXP (n:num) <= (y:num) EXP (n:num) [9]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,9;
|miz}));;

let EXP_MONO_LT = Miz3_inline.prove
 (`!x y n. x EXP n < y EXP n <=> x < y /\ ~(n = 0)`,
  ("@binding:arith.ml:1053:4:EXP_MONO_LT:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) EXP (n:num) < (y:num) EXP (n:num)) =
    ((x:num) < (y:num) /\ ~((n:num) = 0)) [1] by REWRITE_TAC [GSYM NOT_LE; EXP_MONO_LE; DE_MORGAN_THM];
|miz}));;

let EXP_MONO_EQ = Miz3_inline.prove
 (`!x y n. x EXP n = y EXP n <=> x = y \/ n = 0`,
  ("@binding:arith.ml:1057:4:EXP_MONO_EQ:0", {miz|!(x:num) (y:num) (n:num).
    ((x:num) EXP (n:num) = (y:num) EXP (n:num)) =
    ((x:num) = (y:num) \/ (n:num) = 0) [1]
proof
  !(x:num) (y:num) (n:num).
      (((x:num) <= (y:num) \/ (n:num) <= 0 /\ 0 <= (n:num)) /\
       ((y:num) <= (x:num) \/ (n:num) <= 0 /\ 0 <= (n:num))) =
      ((x:num) <= (y:num) /\ (y:num) <= (x:num) \/
       (n:num) <= 0 /\ 0 <= (n:num)) [2] by CONV_TAC TAUT;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM LE_ANTISYM; EXP_MONO_LE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Division and modulus, via existence proof of their basic property.        *)
(* ------------------------------------------------------------------------- *)

let DIVMOD_EXIST = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> ?q r. (m = q * n + r) /\ r < n`,
  ("@binding:arith.ml:1065:4:DIVMOD_EXIST:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0)
    ==> (?(q:num) (r:num).
             (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [1]
proof
  let m n be num;
  assume ~((n:num) = 0) [2];
  !(r:num).
      (?(q:num). (m:num) = (q:num) * (n:num) + (r:num)) /\
      (!(m':num).
           (m':num) < (r:num)
           ==> ~(?(q:num). (m:num) = (q:num) * (n:num) + (m':num)))
      ==> (?(q:num) (r':num).
               (m:num) = (q:num) * (n:num) + (r':num) /\
               (r':num) < (n:num)) [3]
  proof
    let r be num;
    !(q:num).
        (m:num) = (q:num) * (n:num) + (r:num)
        ==> (!(m':num).
                 (m':num) < (r:num)
                 ==> ~(?(q':num).
                           (m:num) = (q':num) * (n:num) + (m':num)))
        ==> (?(q':num) (r':num).
                 (m:num) = (q':num) * (n:num) + (r':num) /\
                 (r':num) < (n:num)) [4]
    proof
      let q be num;
      assume (m:num) = (q:num) * (n:num) + (r:num) [5];
      !(d:num).
          (m:num) = (q:num) * (n:num) + (n:num) + (d:num)
          ==> ~(!(m':num).
                    (m':num) < (n:num) + (d:num)
                    ==> ~(?(q':num).
                              (q:num) * (n:num) + (n:num) + (d:num) =
                              (q':num) * (n:num) + (m':num))) [6]
      proof
        let d be num;
        assume (m:num) = (q:num) * (n:num) + (n:num) + (d:num) [7];
        0 < (n:num) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM NOT_LE; LE]),2,7;
        (d:num) < (n:num) + (d:num) /\
        (q:num) * (n:num) + (n:num) + (d:num) =
        ((q:num) * (n:num) + 1 * (n:num)) + (d:num) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_ASSOC; LT_ADDR]),2,7,8;
        (d:num) < (n:num) + (d:num) /\
        (q:num) * (n:num) + (n:num) + (d:num) =
        ((q:num) + 1) * (n:num) + (d:num) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),2,7,9;
        ?(q':num).
            (d:num) < (n:num) + (d:num) /\
            (q:num) * (n:num) + (n:num) + (d:num) =
            (q':num) * (n:num) + (d:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "q + 1")),2,7,10;
        ~((d:num) < (n:num) + (d:num)
          ==> ~(?(q':num).
                    (q:num) * (n:num) + (n:num) + (d:num) =
                    (q':num) * (n:num) + (d:num))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP; RIGHT_AND_EXISTS_THM]),2,7,11;
        ?(m':num).
            ~((m':num) < (n:num) + (d:num)
              ==> ~(?(q':num).
                        (q:num) * (n:num) + (n:num) + (d:num) =
                        (q':num) * (n:num) + (m':num))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "d:num")),2,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM]),2,7,13;
      (n:num) <= (r:num)
      ==> ~(!(m':num).
                (m':num) < (r:num)
                ==> ~(?(q':num).
                          (q:num) * (n:num) + (r:num) =
                          (q':num) * (n:num) + (m':num))) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)
     (REWRITE_RULE [LE_EXISTS]))),2,5,6;
      ~((m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num))
      ==> ~(!(m':num).
                (m':num) < (r:num)
                ==> ~(?(q':num).
                          (m:num) = (q':num) * (n:num) + (m':num))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NOT_LT]),2,5,14;
      (!(m':num).
           (m':num) < (r:num)
           ==> ~(?(q':num). (m:num) = (q':num) * (n:num) + (m':num)))
      ==> (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC CONTRAPOS_CONV),2,5,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MAP_EVERY EXISTS_TAC [parse_term "q:num"; parse_term "r:num"])
       (MP_TAC th))),2,5,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "q:num")) MP_TAC)),2,4;
  (?(n':num).
       (?(q:num). (m:num) = (q:num) * (n:num) + (n':num)) /\
       (!(m':num).
            (m':num) < (n':num)
            ==> ~(?(q:num). (m:num) = (q:num) * (n:num) + (m':num))))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [17]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") MP_TAC)),2,3;
  ((m:num) = 0 * (n:num) + (m:num)
   ==> (?(n':num).
            (?(q:num). (m:num) = (q:num) * (n:num) + (n':num)) /\
            (!(m':num).
                 (m':num) < (n':num)
                 ==> ~(?(q:num).
                           (m:num) = (q:num) * (n:num) + (m':num)))))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [18]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),2,17;
  (!(n':num) (q:num).
       (m:num) = (q:num) * (n:num) + (n':num)
       ==> (?(n'':num).
                (?(q':num). (m:num) = (q':num) * (n:num) + (n'':num)) /\
                (!(m':num).
                     (m':num) < (n'':num)
                     ==> ~(?(q':num).
                               (m:num) = (q':num) * (n:num) + (m':num)))))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "0"]))),2,18;
  ((?(n':num) (q:num). (m:num) = (q:num) * (n:num) + (n':num))
   ==> (?(n':num).
            (?(q:num). (m:num) = (q:num) * (n:num) + (n':num)) /\
            (!(m':num).
                 (m':num) < (n':num)
                 ==> ~(?(q:num).
                           (m:num) = (q:num) * (n:num) + (m':num)))))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [20]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,19;
  (?(n':num) (q:num). (m:num) = (q:num) * (n:num) + (n':num)) =
  (?(n':num).
       (?(q:num). (m:num) = (q:num) * (n:num) + (n':num)) /\
       (!(m':num).
            (m':num) < (n':num)
            ==> ~(?(q:num). (m:num) = (q:num) * (n:num) + (m':num))))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [21]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE)),2,20;
  (?(n':num).
       (\(r:num). ?(q:num). (m:num) = (q:num) * (n:num) + (r:num))
       (n':num)) =
  (?(n':num).
       (\(r:num). ?(q:num). (m:num) = (q:num) * (n:num) + (r:num))
       (n':num) /\
       (!(m':num).
            (m':num) < (n':num)
            ==> ~(\(r:num).
                      ?(q:num). (m:num) = (q:num) * (n:num) + (r:num))
                 (m':num)))
  ==> (?(q:num) (r:num).
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) [22]
    by MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC),2,21;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "\\r. ?q. m = q * n + r") num_WOP)),2,22;
|miz}));;

let DIVMOD_EXIST_0 = Miz3_inline.prove
 (`!m n. ?q r. if n = 0 then q = 0 /\ r = m
               else m = q * n + r /\ r < n`,
  ("@binding:arith.ml:1085:4:DIVMOD_EXIST_0:0", {miz|!(m:num) (n:num).
    ?(q:num) (r:num).
        if (n:num) = 0
        then (q:num) = 0 /\ (r:num) = (m:num)
        else (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (?(q:num) (r:num).
           if (n:num) = 0
           then (q:num) = 0 /\ (r:num) = (m:num)
           else (m:num) = (q:num) * (n:num) + (r:num) /\
                (r:num) < (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVMOD_EXIST; RIGHT_EXISTS_AND_THM; EXISTS_REFL]),3;
  ~((n:num) = 0)
  ==> (?(q:num) (r:num).
           if (n:num) = 0
           then (q:num) = 0 /\ (r:num) = (m:num)
           else (m:num) = (q:num) * (n:num) + (r:num) /\
                (r:num) < (n:num)) [4]
  proof
    assume ~((n:num) = 0) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVMOD_EXIST; RIGHT_EXISTS_AND_THM; EXISTS_REFL]),5;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let DIVISION_0 =  new_specification ["DIV"; "MOD"]
  (REWRITE_RULE[SKOLEM_THM] DIVMOD_EXIST_0);;

let DIVISION = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> (m = m DIV n * n + m MOD n) /\ m MOD n < n`,
  ("@binding:arith.ml:1094:4:DIVISION:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0)
    ==> (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
        (m:num) MOD (n:num) < (n:num) [1] by MESON_TAC [DIVISION_0];
|miz}));;

let DIV_ZERO = Miz3_inline.prove
 (`!n. n DIV 0 = 0`,
  ("@binding:arith.ml:1098:4:DIV_ZERO:0", {miz|!(n:num). (n:num) DIV 0 = 0 [1] by MESON_TAC [DIVISION_0];
|miz}));;

let MOD_ZERO = Miz3_inline.prove
 (`!n. n MOD 0 = n`,
  ("@binding:arith.ml:1102:4:MOD_ZERO:0", {miz|!(n:num). (n:num) MOD 0 = (n:num) [1] by MESON_TAC [DIVISION_0];
|miz}));;

let DIVISION_SIMP = Miz3_inline.prove
 (`(!m n. m DIV n * n + m MOD n = m) /\
   (!m n. n * m DIV n + m MOD n = m)`,
  ("@binding:arith.ml:1106:4:DIVISION_SIMP:0", {miz|(!(m:num) (n:num).
     (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) = (m:num)) /\
(!(m:num) (n:num).
     (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) = (m:num)) [1]
proof
  !(n:num) (m:num).
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) = (m:num) [2]
  proof
    let n m be num;
    (n:num) = 0
    ==> (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) = (m:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES]),4;
    ~((n:num) = 0)
    ==> (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) = (m:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) = (m:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVISION; MULT_SYM]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES]),6,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  !(n:num) (m:num).
      (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) = (m:num) [8]
  proof
    let n m be num;
    (n:num) = 0
    ==> (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) = (m:num) [9]
    proof
      assume (n:num) = 0 [10];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES]),10;
    ~((n:num) = 0)
    ==> (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) = (m:num) [11]
    proof
      assume ~((n:num) = 0) [12];
      (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) = (m:num) [13]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVISION; MULT_SYM]),12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES]),12,13;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),9,11;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
|miz}));;

let EQ_DIVMOD = Miz3_inline.prove
 (`!p m n. m DIV p = n DIV p /\ m MOD p = n MOD p <=> m = n`,
  ("@binding:arith.ml:1113:4:EQ_DIVMOD:0", {miz|!(p:num) (m:num) (n:num).
    ((m:num) DIV (p:num) = (n:num) DIV (p:num) /\
     (m:num) MOD (p:num) = (n:num) MOD (p:num)) =
    (m:num) =
    (n:num) [1] by MESON_TAC [DIVISION_SIMP];
|miz}));;

let MOD_LT_EQ = Miz3_inline.prove
 (`!m n. m MOD n < n <=> ~(n = 0)`,
  ("@binding:arith.ml:1117:4:MOD_LT_EQ:0", {miz|!(m:num) (n:num). ((m:num) MOD (n:num) < (n:num)) = ~((n:num) = 0) [1] by MESON_TAC [DIVISION; LE_1; CONJUNCT1 LT];
|miz}));;

let MOD_LT_EQ_LT = Miz3_inline.prove
 (`!m n. m MOD n < n <=> 0 < n`,
  ("@binding:arith.ml:1121:4:MOD_LT_EQ_LT:0", {miz|!(m:num) (n:num). ((m:num) MOD (n:num) < (n:num)) = (0 < (n:num)) [1] by MESON_TAC [DIVISION; LE_1; CONJUNCT1 LT];
|miz}));;

let DIVMOD_UNIQ_LEMMA = Miz3_inline.prove
 (`!m n q1 r1 q2 r2. ((m = q1 * n + r1) /\ r1 < n) /\
                     ((m = q2 * n + r2) /\ r2 < n)
                     ==> (q1 = q2) /\ (r1 = r2)`,
  ("@binding:arith.ml:1125:4:DIVMOD_UNIQ_LEMMA:0", {miz|!(m:num) (n:num) (q1:num) (r1:num) (q2:num) (r2:num).
    ((m:num) = (q1:num) * (n:num) + (r1:num) /\ (r1:num) < (n:num)) /\
    (m:num) = (q2:num) * (n:num) + (r2:num) /\
    (r2:num) < (n:num)
    ==> (q1:num) = (q2:num) /\ (r1:num) = (r2:num) [1]
proof
  !(m:num) (n:num) (q1:num) (q2:num) (r1:num) (r2:num).
      ((m:num) = (q1:num) * (n:num) + (r1:num) /\ (r1:num) < (n:num)) /\
      (m:num) = (q2:num) * (n:num) + (r2:num) /\
      (r2:num) < (n:num)
      ==> (q1:num) = (q2:num) /\ (r1:num) = (r2:num) [2]
  proof
    let m n q1 q2 r1 r2 be num;
    (r2:num) < (n:num)
    ==> (m:num) = (q2:num) * (n:num) + (r2:num)
    ==> (r1:num) < (n:num)
    ==> (m:num) = (q1:num) * (n:num) + (r1:num)
    ==> (q1:num) = (q2:num) /\ (r1:num) = (r2:num) [3]
    proof
      assume (r2:num) < (n:num) [4];
      assume (m:num) = (q2:num) * (n:num) + (r2:num) [5];
      assume (r1:num) < (n:num) [6];
      assume (m:num) = (q1:num) * (n:num) + (r1:num) [7];
      !(d:num).
          (q1:num) * (n:num) + (r1:num) =
          ((q1:num) + (d:num)) * (n:num) + (r2:num)
          ==> (r1:num) = (r2:num) [8]
      proof
        let d be num;
        (r1:num) = (d:num) * (n:num) + (r2:num) ==> (r1:num) = (r2:num) [9]
        proof
          assume (r1:num) = (d:num) * (n:num) + (r2:num) [10];
          (n:num) * 0 + (r2:num) < (n:num)
          ==> (n:num) * 0 + (r2:num) = (r2:num) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; GSYM NOT_LE; LE_ADD; GSYM ADD_ASSOC]),7,4,10;
          !(d':num).
              ((n:num) * (d':num) + (r2:num) < (n:num)
               ==> (n:num) * (d':num) + (r2:num) = (r2:num))
              ==> (n:num) * (SUC:num->num) (d':num) + (r2:num) <
                  (n:num)
              ==> (n:num) * (SUC:num->num) (d':num) + (r2:num) =
                  (r2:num) [12]
          proof
            let d' be num;
            assume (n:num) * (d':num) + (r2:num) < (n:num)
                   ==> (n:num) * (d':num) + (r2:num) = (r2:num) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; GSYM NOT_LE; LE_ADD; GSYM ADD_ASSOC]),7,4,10,13;
          !(d:num).
              (n:num) * (d:num) + (r2:num) < (n:num)
              ==> (n:num) * (d:num) + (r2:num) = (r2:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),7,4,10,11,12;
          (n:num) * (d:num) + (r2:num) < (n:num)
          ==> (n:num) * (d:num) + (r2:num) = (r2:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),7,4,10,14;
          (d:num) * (n:num) + (r2:num) < (n:num)
          ==> (d:num) * (n:num) + (r2:num) = (r2:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),7,4,10,15;
          (r1:num) < (n:num) ==> (r1:num) = (r2:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,4,10,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "r1 < n")),7,6,4,10,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; EQ_ADD_LCANCEL]),7,6,4,9;
      (q1:num) <= (q2:num)
      ==> (q1:num) * (n:num) + (r1:num) = (q2:num) * (n:num) + (r2:num)
      ==> (r1:num) = (r2:num) [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),7,6,4,8;
      !(d:num).
          ((q2:num) + (d:num)) * (n:num) + (r1:num) =
          (q2:num) * (n:num) + (r2:num)
          ==> (r1:num) = (r2:num) [19]
      proof
        let d be num;
        (r2:num) = (d:num) * (n:num) + (r1:num) ==> (r1:num) = (r2:num) [20]
        proof
          assume (r2:num) = (d:num) * (n:num) + (r1:num) [21];
          (n:num) * 0 + (r1:num) < (n:num)
          ==> (r1:num) = (n:num) * 0 + (r1:num) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; GSYM NOT_LE; LE_ADD; GSYM ADD_ASSOC]),7,6,21;
          !(d':num).
              ((n:num) * (d':num) + (r1:num) < (n:num)
               ==> (r1:num) = (n:num) * (d':num) + (r1:num))
              ==> (n:num) * (SUC:num->num) (d':num) + (r1:num) <
                  (n:num)
              ==> (r1:num) =
                  (n:num) * (SUC:num->num) (d':num) + (r1:num) [23]
          proof
            let d' be num;
            assume (n:num) * (d':num) + (r1:num) < (n:num)
                   ==> (r1:num) = (n:num) * (d':num) + (r1:num) [24];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; GSYM NOT_LE; LE_ADD; GSYM ADD_ASSOC]),7,6,21,24;
          !(d:num).
              (n:num) * (d:num) + (r1:num) < (n:num)
              ==> (r1:num) = (n:num) * (d:num) + (r1:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),7,6,21,22,23;
          (n:num) * (d:num) + (r1:num) < (n:num)
          ==> (r1:num) = (n:num) * (d:num) + (r1:num) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),7,6,21,25;
          (d:num) * (n:num) + (r1:num) < (n:num)
          ==> (r1:num) = (d:num) * (n:num) + (r1:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),7,6,21,26;
          (r2:num) < (n:num) ==> (r1:num) = (r2:num) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,21,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "r2 < n")),7,6,4,21,28;
        (d:num) * (n:num) + (r1:num) = (r2:num) ==> (r1:num) = (r2:num) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),7,6,4,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; EQ_ADD_LCANCEL]),7,6,4,29;
      (q2:num) <= (q1:num)
      ==> (q1:num) * (n:num) + (r1:num) = (q2:num) * (n:num) + (r2:num)
      ==> (r1:num) = (r2:num) [30] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),7,6,4,19;
      (q1:num) * (n:num) + (r1:num) = (q2:num) * (n:num) + (r2:num)
      ==> (r1:num) = (r2:num) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN MP_TAC
  (SPECL [parse_term "q1:num"; parse_term "q2:num"] LE_CASES)),7,6,4,18,30;
      (m:num) = (q2:num) * (n:num) + (r2:num) ==> (r1:num) = (r2:num) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,4,31;
      (r1:num) = (r2:num) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m = q2 * n + r2")),7,6,5,4,32;
      (r2:num) < (n:num)
      ==> (m:num) = (q2:num) * (n:num) + (r2:num)
      ==> (r2:num) < (n:num)
      ==> (m:num) = (q1:num) * (n:num) + (r2:num)
      ==> (q1:num) = (q2:num) /\ (r2:num) = (r2:num) [34]
      proof
        assume (r2:num) < (n:num) [35];
        assume (m:num) = (q2:num) * (n:num) + (r2:num) [36];
        assume (r2:num) < (n:num) [37];
        assume (m:num) = (q1:num) * (n:num) + (r2:num) [38];
        (n:num) = 0
        ==> (r2:num) < (n:num)
        ==> (r2:num) < (n:num)
        ==> (q2:num) = (q1:num) \/ (n:num) = 0
        ==> (q2:num) = (q1:num) [39]
        proof
          assume (n:num) = 0 [40];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM NOT_LE; LE_0]),36,40;
        ~((n:num) = 0)
        ==> (r2:num) < (n:num)
        ==> (r2:num) < (n:num)
        ==> (q2:num) = (q1:num) \/ (n:num) = 0
        ==> (q2:num) = (q1:num) [41]
        proof
          assume ~((n:num) = 0) [42];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM NOT_LE; LE_0]),36,42;
        (r2:num) < (n:num)
        ==> (r2:num) < (n:num)
        ==> (q2:num) = (q1:num) \/ (n:num) = 0
        ==> (q2:num) = (q1:num) [43]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),36,39,41;
        (q2:num) = (q1:num) \/ (n:num) = 0 ==> (q2:num) = (q1:num) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (UNDISCH_TAC (parse_term "r2 < n"))),37,36,37,43;
        (m:num) = (q1:num) * (n:num) + (r2:num) ==> (q2:num) = (q1:num) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EQ_ADD_RCANCEL; EQ_MULT_RCANCEL]),37,36,37,44;
        (q2:num) = (q1:num) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m = q1 * n + r2")),38,37,36,37,45;
        (q1:num) = (q2:num) [47]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),38,37,36,37,46;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),38,37,36,37,47;
      (r1:num) = (r2:num)
      ==> (q1:num) = (q2:num) /\ (r1:num) = (r2:num) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,6,5,4,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r1:num = r2") MP_TAC),7,6,5,4,33,48;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIVMOD_UNIQ = Miz3_inline.prove
 (`!m n q r. (m = q * n + r) /\ r < n ==> (m DIV n = q) /\ (m MOD n = r)`,
  ("@binding:arith.ml:1149:4:DIVMOD_UNIQ:0", {miz|!(m:num) (n:num) (q:num) (r:num).
    (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
    ==> (m:num) DIV (n:num) = (q:num) /\ (m:num) MOD (n:num) = (r:num) [1]
proof
  !(q:num) (m:num) (n:num) (r:num).
      (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
      ==> (m:num) DIV (n:num) = (q:num) /\
          (m:num) MOD (n:num) = (r:num) [2]
  proof
    let q m n r be num;
    (r:num) < (n:num)
    ==> (q:num) * (n:num) + (r:num) = (m:num)
    ==> (m:num) DIV (n:num) = (q:num) /\ (m:num) MOD (n:num) = (r:num) [3]
    proof
      assume (r:num) < (n:num) [4];
      assume (q:num) * (n:num) + (r:num) = (m:num) [5];
      (n:num) = 0 ==> (F:bool) [6]
      proof
        assume (n:num) = 0 [7];
        (r:num) < (n:num) ==> (F:bool) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM NOT_LE; LE_0]),5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "r < n")),5,4,7,8;
      ~((n:num) = 0) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,6;
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVISION),5,4,9;
      ((m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
       (m:num) MOD (n:num) < (n:num)) /\
      (m:num) = (q:num) * (n:num) + (r:num) /\
      (r:num) < (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,10;
      ?(m':num) (n':num).
          ((m':num) =
           (m:num) DIV (n:num) * (n':num) + (m:num) MOD (n:num) /\
           (m:num) MOD (n:num) < (n':num)) /\
          (m':num) = (q:num) * (n':num) + (r:num) /\
          (r:num) < (n':num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "m:num"; parse_term "n:num"]),5,4,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIVMOD_UNIQ_LEMMA),5,4,12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (CONJUNCTS_THEN ASSUME_TAC) GSYM)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_UNIQ = Miz3_inline.prove
 (`!m n q r. (m = q * n + r) /\ r < n ==> (m MOD n = r)`,
  ("@binding:arith.ml:1158:4:MOD_UNIQ:0", {miz|!(m:num) (n:num) (q:num) (r:num).
    (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
    ==> (m:num) MOD (n:num) = (r:num) [1]
proof
  !(q:num) (m:num) (n:num) (r:num).
      (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
      ==> (m:num) MOD (n:num) = (r:num) [2]
  proof
    let q m n r be num;
  qed by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP DIVMOD_UNIQ th]);
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIV_UNIQ = Miz3_inline.prove
 (`!m n q r. (m = q * n + r) /\ r < n ==> (m DIV n = q)`,
  ("@binding:arith.ml:1163:4:DIV_UNIQ:0", {miz|!(m:num) (n:num) (q:num) (r:num).
    (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
    ==> (m:num) DIV (n:num) = (q:num) [1]
proof
  !(r:num) (m:num) (n:num) (q:num).
      (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
      ==> (m:num) DIV (n:num) = (q:num) [2]
  proof
    let r m n q be num;
  qed by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP DIVMOD_UNIQ th]);
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIV_0,MOD_0 = ((Miz3_inline.theorem "@binding:arith.ml:1168:4:DIV_0:0" {miz|!(n:num). 0 DIV (n:num) = 0 [1]
proof
  !(n:num). 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [2]
  proof
    let n be num;
    (n:num) = 0 ==> 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0) ==> 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [5]
    proof
      assume ~((n:num) = 0) [6];
      0 = 0 * (n:num) + 0 /\ 0 < (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_NZ]),6;
      0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIV_ZERO; MOD_ZERO]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(n:num). 0 DIV (n:num) = 0) /\ (!(n:num). 0 MOD (n:num) = 0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. 0 DIV n = 0) /\\ (!n. 0 MOD n = 0)") (ACCEPT_TAC o CONJUNCT1)),9;
|miz}),(Miz3_inline.theorem "@binding:arith.ml:1168:10:MOD_0:0" {miz|!(n:num). 0 MOD (n:num) = 0 [1]
proof
  !(n:num). 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [2]
  proof
    let n be num;
    (n:num) = 0 ==> 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIV_ZERO; MOD_ZERO]),4;
    ~((n:num) = 0) ==> 0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [5]
    proof
      assume ~((n:num) = 0) [6];
      0 = 0 * (n:num) + 0 /\ 0 < (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_NZ]),6;
      0 DIV (n:num) = 0 /\ 0 MOD (n:num) = 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIV_ZERO; MOD_ZERO]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
  (!(n:num). 0 DIV (n:num) = 0) /\ (!(n:num). 0 MOD (n:num) = 0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. 0 DIV n = 0) /\\ (!n. 0 MOD n = 0)") (ACCEPT_TAC o CONJUNCT2)),9;
|miz}));;

let DIV_MULT,MOD_MULT = ((Miz3_inline.theorem "@binding:arith.ml:1175:4:DIV_MULT:0" {miz|!(m:num) (n:num).
    ~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num) [1]
proof
  !(n:num) (m:num).
      (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [2]
  proof
    let n m be num;
    (m:num) = 0
    ==> (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
        ((m:num) * (n:num)) MOD (m:num) = 0 [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_0]),4;
    ~((m:num) = 0)
    ==> (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
        ((m:num) * (n:num)) MOD (m:num) = 0 [5]
    proof
      assume ~((m:num) = 0) [6];
      (m:num) * (n:num) = (n:num) * (m:num) + 0 /\ 0 < (m:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; MULT_AC; LT_NZ]),6;
      ((m:num) * (n:num)) DIV (m:num) = (n:num) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_0]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  !(m:num) (n:num).
      (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:num) (n:num).
       ~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
  (!(m:num) (n:num). ((m:num) * (n:num)) MOD (m:num) = 0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. ~(m = 0) ==> (m * n) DIV m = n) /\\\n   (!m n. (m * n) MOD m = 0)") (ACCEPT_TAC o CONJUNCT1)),10;
|miz}),(Miz3_inline.theorem "@binding:arith.ml:1175:13:MOD_MULT:0" {miz|!(m:num) (n:num). ((m:num) * (n:num)) MOD (m:num) = 0 [1]
proof
  !(n:num) (m:num).
      (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [2]
  proof
    let n m be num;
    (m:num) = 0
    ==> (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
        ((m:num) * (n:num)) MOD (m:num) = 0 [3]
    proof
      assume (m:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_0]),4;
    ~((m:num) = 0)
    ==> (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
        ((m:num) * (n:num)) MOD (m:num) = 0 [5]
    proof
      assume ~((m:num) = 0) [6];
      (m:num) * (n:num) = (n:num) * (m:num) + 0 /\ 0 < (m:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; MULT_AC; LT_NZ]),6;
      ((m:num) * (n:num)) DIV (m:num) = (n:num) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_0]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  !(m:num) (n:num).
      (~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
      ((m:num) * (n:num)) MOD (m:num) = 0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:num) (n:num).
       ~((m:num) = 0) ==> ((m:num) * (n:num)) DIV (m:num) = (n:num)) /\
  (!(m:num) (n:num). ((m:num) * (n:num)) MOD (m:num) = 0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n. ~(m = 0) ==> (m * n) DIV m = n) /\\\n   (!m n. (m * n) MOD m = 0)") (ACCEPT_TAC o CONJUNCT2)),10;
|miz}));;

let MOD_LT = Miz3_inline.prove
 (`!m n. m < n ==> m MOD n = m`,
  ("@binding:arith.ml:1183:4:MOD_LT:0", {miz|!(m:num) (n:num). (m:num) < (n:num) ==> (m:num) MOD (n:num) = (m:num) [1]
proof
  !(n:num) (m:num). (m:num) < (n:num) ==> (m:num) MOD (n:num) = (m:num) [2]
  proof
    let n m be num;
    assume (m:num) < (n:num) [3];
    (m:num) = 0 * (n:num) + (m:num) /\ (m:num) < (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),3;
    ?(q:num).
        (m:num) = (q:num) * (n:num) + (m:num) /\ (m:num) < (n:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_UNIQ),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MOD_EQ_SELF = Miz3_inline.prove
 (`!m n. m MOD n = m <=> n = 0 \/ m < n`,
  ("@binding:arith.ml:1188:4:MOD_EQ_SELF:0", {miz|!(m:num) (n:num).
    ((m:num) MOD (n:num) = (m:num)) =
    ((n:num) = 0 \/ (m:num) < (n:num)) [1] by MESON_TAC [MOD_ZERO; MOD_LT; DIVISION; LE_1];
|miz}));;

let MOD_CASES = Miz3_inline.prove
 (`!n p. n < 2 * p ==> n MOD p = if n < p then n else n - p`,
  ("@binding:arith.ml:1192:4:MOD_CASES:0", {miz|!(n:num) (p:num).
    (n:num) < 2 * (p:num)
    ==> (n:num) MOD (p:num) =
        (if (n:num) < (p:num) then (n:num) else (n:num) - (p:num)) [1]
proof
  let n p be num;
  assume (n:num) < 2 * (p:num) [2];
  (n:num) < (p:num) ==> (n:num) MOD (p:num) = (n:num) [3]
  proof
    assume (n:num) < (p:num) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MOD_LT]),2,4;
  ~((n:num) < (p:num)) ==> (n:num) MOD (p:num) = (n:num) - (p:num) [5]
  proof
    assume ~((n:num) < (p:num)) [6];
    (p:num) <= (n:num)
    ==> (n:num) = 1 * (p:num) + (n:num) - (p:num) /\
        (n:num) - (p:num) < (p:num) [7]
    proof
      assume (p:num) <= (n:num) [8];
      (n:num) = (p:num) + (n:num) - (p:num) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [SUB_ADD; ADD_SYM]),2,8;
      (n:num) = 1 * (p:num) + (n:num) - (p:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),2,8,9;
      (n:num) - (p:num) < (p:num) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT_ADD_RCANCEL; SUB_ADD; MULT_2; LT_ADD2]),2,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,10,11;
    (n:num) = 1 * (p:num) + (n:num) - (p:num) /\
    (n:num) - (p:num) < (p:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),2,6,7;
    ?(q:num).
        (n:num) = (q:num) * (p:num) + (n:num) - (p:num) /\
        (n:num) - (p:num) < (p:num) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "1")),2,6,12;
    (n:num) MOD (p:num) = (n:num) - (p:num) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),2,6,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MOD_LT]),2,6,14;
qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,3,5;
|miz}));;

let MOD_ADD_CASES = Miz3_inline.prove
 (`!m n p.
        m < p /\ n < p
        ==> (m + n) MOD p = if m + n < p then m + n else (m + n) - p`,
  ("@binding:arith.ml:1200:4:MOD_ADD_CASES:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) < (p:num) /\ (n:num) < (p:num)
    ==> ((m:num) + (n:num)) MOD (p:num) =
        (if (m:num) + (n:num) < (p:num)
         then (m:num) + (n:num)
         else ((m:num) + (n:num)) - (p:num)) [1]
proof
  !(m:num) (n:num) (p:num).
      (n:num) < (p:num)
      ==> (m:num) < (p:num)
      ==> ((m:num) + (n:num)) MOD (p:num) =
          (if (m:num) + (n:num) < (p:num)
           then (m:num) + (n:num)
           else ((m:num) + (n:num)) - (p:num)) [2]
  proof
    let m n p be num;
    assume (n:num) < (p:num) [3];
    assume (m:num) < (p:num) [4];
    (m:num) + (n:num) < (p:num) + (p:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT_ADD2]),4,3;
    (m:num) + (n:num) < 2 * (p:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_2]),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_CASES),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MOD_EQ = Miz3_inline.prove
 (`!m n p q. m = n + q * p ==> m MOD p = n MOD p`,
  ("@binding:arith.ml:1207:4:MOD_EQ:0", {miz|!(m:num) (n:num) (p:num) (q:num).
    (m:num) = (n:num) + (q:num) * (p:num)
    ==> (m:num) MOD (p:num) = (n:num) MOD (p:num) [1]
proof
  !(q:num) (m:num) (n:num) (p:num).
      (m:num) = (n:num) + (q:num) * (p:num)
      ==> (m:num) MOD (p:num) = (n:num) MOD (p:num) [2]
  proof
    let q m n p be num;
    (p:num) = 0
    ==> (m:num) = (n:num) + (q:num) * (p:num)
    ==> (m:num) MOD (p:num) = (n:num) MOD (p:num) [3]
    proof
      assume (p:num) = 0 [4];
      (n:num) MOD 0 = (n:num) MOD 0 [5]
        by MIZ3_HOL_CONTEXT [""] (REFL_TAC),4;
      (m:num) = (n:num) ==> (m:num) MOD 0 = (n:num) MOD 0 [6]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),4,6;
    ~((p:num) = 0)
    ==> (m:num) = (n:num) + (q:num) * (p:num)
    ==> (m:num) MOD (p:num) = (n:num) MOD (p:num) [7]
    proof
      assume ~((p:num) = 0) [8];
      (n:num) MOD (p:num) < (p:num)
      ==> (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) = (n:num)
      ==> (n:num) + (q:num) * (p:num) =
          ((q:num) + (n:num) DIV (p:num)) * (p:num) +
          (n:num) MOD (p:num) /\
          (n:num) MOD (p:num) < (p:num) [9]
      proof
        assume (n:num) MOD (p:num) < (p:num) [10];
        assume (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) =
               (n:num) [11];
        (n:num) + (q:num) * (p:num) = (q:num) * (p:num) + (n:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC ADD_SYM),11,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC]),11,10,12;
      (!(m:num).
           (m:num) =
           (m:num) DIV (p:num) * (p:num) + (m:num) MOD (p:num) /\
           (m:num) MOD (p:num) < (p:num))
      ==> (n:num) + (q:num) * (p:num) =
          ((q:num) + (n:num) DIV (p:num)) * (p:num) +
          (n:num) MOD (p:num) /\
          (n:num) MOD (p:num) < (p:num) [13]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) ((o) STRIP_ASSUME_TAC GSYM) (SPEC (parse_term "n:num")))),9;
      (n:num) + (q:num) * (p:num) =
      ((q:num) + (n:num) DIV (p:num)) * (p:num) + (n:num) MOD (p:num) /\
      (n:num) MOD (p:num) < (p:num) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (MATCH_MP DIVISION))),8,13;
      ?(q':num).
          (n:num) + (q:num) * (p:num) =
          (q':num) * (p:num) + (n:num) MOD (p:num) /\
          (n:num) MOD (p:num) < (p:num) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "q + n DIV p")),8,14;
      ((n:num) + (q:num) * (p:num)) MOD (p:num) = (n:num) MOD (p:num) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_UNIQ),8,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),8,16;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIV_LE = Miz3_inline.prove
 (`!m n. m DIV n <= m`,
  ("@binding:arith.ml:1220:4:DIV_LE:0", {miz|!(m:num) (n:num). (m:num) DIV (n:num) <= (m:num) [1]
proof
  !(n:num) (m:num). (m:num) DIV (n:num) <= (m:num) [2]
  proof
    let n m be num;
    (n:num) = 0 ==> (m:num) DIV (n:num) <= (m:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIV_ZERO; LE_0]),4;
    ~((n:num) = 0) ==> (m:num) DIV (n:num) <= (m:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      ~(0 = 0) ==> (m:num) DIV 0 <= (m:num) DIV 0 * 0 + (m:num) MOD 0 [7]
        by REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD];
      !(n:num).
          (~((n:num) = 0)
           ==> (m:num) DIV (n:num) <=
               (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num))
          ==> ~((SUC:num->num) (n:num) = 0)
          ==> (m:num) DIV (SUC:num->num) (n:num) <=
              (m:num) DIV (SUC:num->num) (n:num) *
              (SUC:num->num) (n:num) +
              (m:num) MOD (SUC:num->num) (n:num) [8]
      proof
        let n be num;
        assume ~((n:num) = 0)
               ==> (m:num) DIV (n:num) <=
                   (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [9];
      qed
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD]),9;
      !(n:num).
          ~((n:num) = 0)
          ==> (m:num) DIV (n:num) <=
              (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [10]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
      ~((n:num) = 0)
      ==> (m:num) DIV (n:num) <=
          (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [11]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),10;
      (m:num) DIV (n:num) <=
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),6,11;
      (m:num) DIV (n:num) <= (m:num) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP DIVISION th])),6,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIV_ZERO; LE_0]),6,13;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIV_MUL_LE = Miz3_inline.prove
 (`!m n. n * (m DIV n) <= m`,
  ("@binding:arith.ml:1228:4:DIV_MUL_LE:0", {miz|!(m:num) (n:num). (n:num) * (m:num) DIV (n:num) <= (m:num) [1]
proof
  !(n:num) (m:num). (n:num) * (m:num) DIV (n:num) <= (m:num) [2]
  proof
    let n m be num;
    (n:num) = 0 ==> (n:num) * (m:num) DIV (n:num) <= (m:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0]),4;
    ~((n:num) = 0) ==> (n:num) * (m:num) DIV (n:num) <= (m:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (n:num) * (m:num) DIV (n:num) <=
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [7]
        by REWRITE_TAC [LE_ADD; MULT_AC];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
      (m:num) MOD (n:num) < (n:num)
      ==> (n:num) * (m:num) DIV (n:num) <= (m:num) [8]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 th])),7;
      (n:num) * (m:num) DIV (n:num) <= (m:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) MP_TAC (SPEC (parse_term "m:num"))) (MATCH_MP DIVISION))),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LE_0]),6,9;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_LE_TWICE = Miz3_inline.prove
 (`!m n. 0 < m /\ m <= n ==> 2 * n MOD m <= n`,
  ("@binding:arith.ml:1236:4:MOD_LE_TWICE:0", {miz|!(m:num) (n:num).
    0 < (m:num) /\ (m:num) <= (n:num)
    ==> 2 * (n:num) MOD (m:num) <= (n:num) [1]
proof
  !(m:num) (n:num).
      (m:num) <= (n:num)
      ==> 0 < (m:num)
      ==> 2 * (n:num) MOD (m:num) <= (n:num) [2]
  proof
    let m n be num;
    assume (m:num) <= (n:num) [3];
    assume 0 < (m:num) [4];
    2 * (m:num) <= (n:num) ==> 2 * (n:num) MOD (m:num) <= (n:num) [5]
    proof
      assume 2 * (m:num) <= (n:num) [6];
      2 * (n:num) MOD (m:num) <= 2 * (m:num) /\ 2 * (m:num) <= (n:num) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LE_MULT_LCANCEL; DIVISION; LT_IMP_LE; LE_1]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "2 * m")),4,3,6,7;
    ~(2 * (m:num) <= (n:num)) ==> 2 * (n:num) MOD (m:num) <= (n:num) [8]
    proof
      assume ~(2 * (m:num) <= (n:num)) [9];
      (n:num) < 2 * (m:num) ==> 2 * (n:num) MOD (m:num) <= (n:num) [10]
      proof
        assume (n:num) < 2 * (m:num) [11];
        (n:num) - (m:num) + (m:num) < (m:num) + (m:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [GSYM MULT_2; SUB_ADD]),4,3,11;
        (n:num) - (m:num) < (m:num) [13] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [MESON [LT_ADD_RCANCEL]
     (parse_term "n - m:num < m <=> (n - m) + m < m + m")]),4,3,11,12;
        (n:num) = (n:num) - (m:num) + 1 * (m:num) /\
        (n:num) - (m:num) < (m:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES; SUB_ADD]),4,3,11,13;
        (n:num) = 1 * (m:num) + (n:num) - (m:num) /\
        (n:num) - (m:num) < (m:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,11,14;
        ?(q:num).
            (n:num) = (q:num) * (m:num) + (n:num) - (m:num) /\
            (n:num) - (m:num) < (m:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),4,3,11,15;
        (n:num) MOD (m:num) = (n:num) - (m:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),4,3,11,16;
        (n:num) MOD (m:num) + (m:num) <= (n:num) [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "n MOD m = n - m")
  (fun th -> ASM_SIMP_TAC [LE_REFL; SUB_ADD; th])),4,3,11,17;
        (m:num) + (n:num) MOD (m:num) <= (n:num) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),4,3,11,18;
        2 * (n:num) MOD (m:num) <= (m:num) + (n:num) MOD (m:num) /\
        (m:num) + (n:num) MOD (m:num) <= (n:num) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MULT_2; LE_ADD_RCANCEL; DIVISION; LT_IMP_LE; LE_1]),4,3,11,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "m + n MOD m")),4,3,11,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE])),4,3,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "2 * m <= n")),4,3,5,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIV_1,MOD_1 = ((Miz3_inline.theorem "@binding:arith.ml:1253:4:DIV_1:0" {miz|!(n:num). (n:num) DIV 1 = (n:num) [1]
proof
  !(n:num). (n:num) DIV 1 = (n:num) /\ (n:num) MOD 1 = 0 [2]
  proof
    let n be num;
    0 < 1 [3] by REWRITE_TAC [ONE; LT];
    (n:num) = (n:num) * 1 + 0 /\ 0 < 1 [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVMOD_UNIQ),4;
  (!(n:num). (n:num) DIV 1 = (n:num)) /\ (!(n:num). (n:num) MOD 1 = 0) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n DIV 1 = n) /\\ (!n. n MOD 1 = 0)") (ACCEPT_TAC o CONJUNCT1)),5;
|miz}),(Miz3_inline.theorem "@binding:arith.ml:1253:10:MOD_1:0" {miz|!(n:num). (n:num) MOD 1 = 0 [1]
proof
  !(n:num). (n:num) DIV 1 = (n:num) /\ (n:num) MOD 1 = 0 [2]
  proof
    let n be num;
    0 < 1 [3] by REWRITE_TAC [ONE; LT];
    (n:num) = (n:num) * 1 + 0 /\ 0 < 1 [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIVMOD_UNIQ),4;
  (!(n:num). (n:num) DIV 1 = (n:num)) /\ (!(n:num). (n:num) MOD 1 = 0) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!n. n DIV 1 = n) /\\ (!n. n MOD 1 = 0)") (ACCEPT_TAC o CONJUNCT2)),5;
|miz}));;

let DIV_LT = Miz3_inline.prove
 (`!m n. m < n ==> m DIV n = 0`,
  ("@binding:arith.ml:1258:4:DIV_LT:0", {miz|!(m:num) (n:num). (m:num) < (n:num) ==> (m:num) DIV (n:num) = 0 [1]
proof
  let m n be num;
  assume (m:num) < (n:num) [2];
  (m:num) = 0 * (n:num) + (m:num) /\ (m:num) < (n:num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),2;
  ?(r:num). (m:num) = 0 * (n:num) + (r:num) /\ (r:num) < (n:num) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "m:num")),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),2,4;
|miz}));;

let MOD_MOD = Miz3_inline.prove
 (`!m n p. (m MOD (n * p)) MOD n = m MOD n`,
  ("@binding:arith.ml:1263:4:MOD_MOD:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) MOD ((n:num) * (p:num)) MOD (n:num) = (m:num) MOD (n:num) [1]
proof
  !(p:num) (m:num) (n:num).
      (m:num) MOD ((n:num) * (p:num)) MOD (n:num) = (m:num) MOD (n:num) [2]
  proof
    let p m n be num;
    (p:num) = 0
    ==> (m:num) MOD ((n:num) * (p:num)) MOD (n:num) =
        (m:num) MOD (n:num) [3]
    proof
      assume (p:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),4;
    ~((p:num) = 0)
    ==> (m:num) MOD ((n:num) * (p:num)) MOD (n:num) =
        (m:num) MOD (n:num) [5]
    proof
      assume ~((p:num) = 0) [6];
      (n:num) = 0
      ==> (m:num) MOD ((n:num) * (p:num)) MOD (n:num) =
          (m:num) MOD (n:num) [7]
      proof
        assume (n:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),6,8;
      ~((n:num) = 0)
      ==> (m:num) MOD ((n:num) * (p:num)) MOD (n:num) =
          (m:num) MOD (n:num) [9]
      proof
        assume ~((n:num) = 0) [10];
        (m:num) =
        (n:num) * (p:num) * (m:num) DIV ((n:num) * (p:num)) +
        (m:num) MOD ((n:num) * (p:num)) /\
        (m:num) MOD ((n:num) * (p:num)) < (n:num) * (p:num)
        ==> (m:num) =
            (n:num) * (p:num) * (m:num) DIV ((n:num) * (p:num)) +
            (m:num) MOD ((n:num) * (p:num)) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])),6,10;
        (~((n:num) * (p:num) = 0)
         ==> (m:num) =
             (m:num) DIV ((n:num) * (p:num)) * (n:num) * (p:num) +
             (m:num) MOD ((n:num) * (p:num)) /\
             (m:num) MOD ((n:num) * (p:num)) < (n:num) * (p:num))
        ==> (m:num) =
            (m:num) MOD ((n:num) * (p:num)) +
            ((m:num) DIV ((n:num) * (p:num)) * (p:num)) * (n:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_0; MULT_AC; ADD_AC]),6,10,11;
        (m:num) =
        (m:num) MOD ((n:num) * (p:num)) +
        ((m:num) DIV ((n:num) * (p:num)) * (p:num)) * (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "m:num"; parse_term "n * p:num"] DIVISION)),6,10,12;
        ?(q:num).
            (m:num) =
            (m:num) MOD ((n:num) * (p:num)) + (q:num) * (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m DIV (n * p) * p")),6,10,13;
        (m:num) MOD (n:num) =
        (m:num) MOD ((n:num) * (p:num)) MOD (n:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_EQ),6,10,14;
        (m:num) MOD ((n:num) * (p:num)) MOD (n:num) =
        (m:num) MOD (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),6,10,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),6,10,16;
      (m:num) MOD ((n:num) * (p:num)) MOD (n:num) = (m:num) MOD (n:num) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),6,17;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_MOD_REFL = Miz3_inline.prove
 (`!m n. (m MOD n) MOD n = m MOD n`,
  ("@binding:arith.ml:1274:4:MOD_MOD_REFL:0", {miz|!(m:num) (n:num). (m:num) MOD (n:num) MOD (n:num) = (m:num) MOD (n:num) [1]
proof
  let m n be num;
  (n:num) = 0 ==> (m:num) MOD (n:num) MOD (n:num) = (m:num) MOD (n:num) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO]),3;
  ~((n:num) = 0)
  ==> (m:num) MOD (n:num) MOD (n:num) = (m:num) MOD (n:num) [4]
  proof
    assume ~((n:num) = 0) [5];
    (m:num) MOD ((n:num) * 1) MOD (n:num) = (m:num) MOD (n:num)
    ==> (m:num) MOD (n:num) MOD (n:num) = (m:num) MOD (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MULT_EQ_0]),5;
    (m:num) MOD (n:num) MOD (n:num) = (m:num) MOD (n:num) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"; parse_term "1"] MOD_MOD)),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO]),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let MOD_MOD_LE = Miz3_inline.prove
 (`!m n p. ~(n = 0) /\ n <= p ==> (m MOD n) MOD p = m MOD n`,
  ("@binding:arith.ml:1281:4:MOD_MOD_LE:0", {miz|!(m:num) (n:num) (p:num).
    ~((n:num) = 0) /\ (n:num) <= (p:num)
    ==> (m:num) MOD (n:num) MOD (p:num) = (m:num) MOD (n:num) [1]
proof
  !(p:num) (m:num) (n:num).
      (n:num) <= (p:num)
      ==> ~((n:num) = 0)
      ==> (m:num) MOD (n:num) MOD (p:num) = (m:num) MOD (n:num) [2]
  proof
    let p m n be num;
    assume (n:num) <= (p:num) [3];
    assume ~((n:num) = 0) [4];
    (m:num) MOD (n:num) < (p:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVISION; LTE_TRANS]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_LT),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MOD_EVEN_2 = Miz3_inline.prove
 (`!m n. EVEN n ==> m MOD n MOD 2 = m MOD 2`,
  ("@binding:arith.ml:1286:4:MOD_EVEN_2:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (m:num) MOD (n:num) MOD 2 = (m:num) MOD 2 [1] by SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; MOD_MOD];
|miz}));;

let DIV_MULT2 = Miz3_inline.prove
 (`!m n p. ~(m = 0) ==> ((m * n) DIV (m * p) = n DIV p)`,
  ("@binding:arith.ml:1290:4:DIV_MULT2:0", {miz|!(m:num) (n:num) (p:num).
    ~((m:num) = 0)
    ==> ((m:num) * (n:num)) DIV ((m:num) * (p:num)) =
        (n:num) DIV (p:num) [1]
proof
  let m n p be num;
  assume ~((m:num) = 0) [2];
  (p:num) = 0
  ==> ((m:num) * (n:num)) DIV ((m:num) * (p:num)) = (n:num) DIV (p:num) [3]
  proof
    assume (p:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIV_ZERO; MULT_CLAUSES]),2,4;
  ~((p:num) = 0)
  ==> ((m:num) * (n:num)) DIV ((m:num) * (p:num)) = (n:num) DIV (p:num) [5]
  proof
    assume ~((p:num) = 0) [6];
    (m:num) = 0 \/
    (n:num) = (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM DIVISION]),2,6;
    (m:num) * (n:num) =
    (m:num) * (n:num) DIV (p:num) * (p:num) +
    (m:num) * (n:num) MOD (p:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; EQ_MULT_LCANCEL]),2,6,7;
    (m:num) * (n:num) =
    (n:num) DIV (p:num) * (m:num) * (p:num) +
    (m:num) * (n:num) MOD (p:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [AC MULT_AC (parse_term "a * b * c:num = b * a * c")]),2,6,8;
    (m:num) * (n:num) =
    (n:num) DIV (p:num) * (m:num) * (p:num) +
    (m:num) * (n:num) MOD (p:num) /\
    (m:num) * (n:num) MOD (p:num) < (m:num) * (p:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LT_MULT_LCANCEL; DIVISION]),2,6,9;
    ?(r:num).
        (m:num) * (n:num) =
        (n:num) DIV (p:num) * (m:num) * (p:num) + (r:num) /\
        (r:num) < (m:num) * (p:num) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m * (n MOD p)")),2,6,10;
    ((m:num) * (n:num)) DIV ((m:num) * (p:num)) = (n:num) DIV (p:num) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),2,6,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIV_ZERO; MULT_CLAUSES]),2,6,12;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,3,5;
|miz}));;

let MOD_MULT2 = Miz3_inline.prove
 (`!m n p. (m * n) MOD (m * p) = m * n MOD p`,
  ("@binding:arith.ml:1300:4:MOD_MULT2:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
    (m:num) * (n:num) MOD (p:num) [1]
proof
  let m n p be num;
  (p:num) = 0
  ==> ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
      (m:num) * (n:num) MOD (p:num) [2]
  proof
    assume (p:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),3;
  ~((p:num) = 0)
  ==> ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
      (m:num) * (n:num) MOD (p:num) [4]
  proof
    assume ~((p:num) = 0) [5];
    (m:num) = 0
    ==> ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
        (m:num) * (n:num) MOD (p:num) [6]
    proof
      assume (m:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),5,7;
    ~((m:num) = 0)
    ==> ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
        (m:num) * (n:num) MOD (p:num) [8]
    proof
      assume ~((m:num) = 0) [9];
      (m:num) = 0 \/
      (n:num) = (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM DIVISION]),5,9;
      (m:num) * (n:num) =
      (m:num) * (n:num) DIV (p:num) * (p:num) +
      (m:num) * (n:num) MOD (p:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; EQ_MULT_LCANCEL]),5,9,10;
      (m:num) * (n:num) =
      (n:num) DIV (p:num) * (m:num) * (p:num) +
      (m:num) * (n:num) MOD (p:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [AC MULT_AC (parse_term "a * b * c:num = b * a * c")]),5,9,11;
      (m:num) * (n:num) =
      (n:num) DIV (p:num) * (m:num) * (p:num) +
      (m:num) * (n:num) MOD (p:num) /\
      (m:num) * (n:num) MOD (p:num) < (m:num) * (p:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LT_MULT_LCANCEL; DIVISION]),5,9,12;
      ?(q:num).
          (m:num) * (n:num) =
          (q:num) * (m:num) * (p:num) + (m:num) * (n:num) MOD (p:num) /\
          (m:num) * (n:num) MOD (p:num) < (m:num) * (p:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n DIV p")),5,9,13;
      ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
      (m:num) * (n:num) MOD (p:num) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),5,9,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),5,9,15;
    ((m:num) * (n:num)) MOD ((m:num) * (p:num)) =
    (m:num) * (n:num) MOD (p:num) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),5,16;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let MOD_EXISTS = Miz3_inline.prove
 (`!m n. (?q. m = n * q) <=> if n = 0 then (m = 0) else (m MOD n = 0)`,
  ("@binding:arith.ml:1311:4:MOD_EXISTS:0", {miz|!(m:num) (n:num).
    (?(q:num). (m:num) = (n:num) * (q:num)) =
    (if (n:num) = 0 then (m:num) = 0 else (m:num) MOD (n:num) = 0) [1]
proof
  let m n be num;
  (n:num) = 0 ==> (?(q:num). (m:num) = (n:num) * (q:num)) = (m:num) = 0 [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES]),3;
  ~((n:num) = 0)
  ==> (?(q:num). (m:num) = (n:num) * (q:num)) = (m:num) MOD (n:num) = 0 [4]
  proof
    assume ~((n:num) = 0) [5];
    !(q:num). (m:num) = (n:num) * (q:num) ==> (m:num) MOD (n:num) = 0 [6]
    proof
      let q be num;
      assume (m:num) = (n:num) * (q:num) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MOD_MULT]),5,7;
    (?(q:num). (m:num) = (n:num) * (q:num)) ==> (m:num) MOD (n:num) = 0 [8]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
    (m:num) MOD (n:num) = 0 ==> (?(q:num). (m:num) = (n:num) * (q:num)) [9]
    proof
      assume (m:num) MOD (n:num) = 0 [10];
      (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVISION]),5,10;
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) =
      (n:num) * (m:num) DIV (n:num) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; MULT_AC]),5,10;
      (m:num) = (n:num) * (m:num) DIV (n:num) [13] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "m = (m DIV n) * n + m MOD n")
  (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),5,10,11,12;
      ?(q:num). (m:num) = (n:num) * (q:num) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m DIV n")),5,10,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MOD_MULT]),5,10,14;
    (?(q:num). (m:num) = (n:num) * (q:num)) = (m:num) MOD (n:num) = 0 [15]
      by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,8,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),5,15;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let LE_RDIV_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (n <= b DIV a <=> a * n <= b)`,
  ("@binding:arith.ml:1320:4:LE_RDIV_EQ:0", {miz|!(a:num) (b:num) (n:num).
    ~((a:num) = 0)
    ==> ((n:num) <= (b:num) DIV (a:num)) =
        ((a:num) * (n:num) <= (b:num)) [1]
proof
  !(a:num) (n:num) (b:num).
      ~((a:num) = 0)
      ==> ((n:num) <= (b:num) DIV (a:num)) =
          ((a:num) * (n:num) <= (b:num)) [2]
  proof
    let a n b be num;
    assume ~((a:num) = 0) [3];
    (n:num) <= (b:num) DIV (a:num) ==> (a:num) * (n:num) <= (b:num) [4]
    proof
      assume (n:num) <= (b:num) DIV (a:num) [5];
      (a:num) * (n:num) <= (a:num) * (b:num) DIV (a:num) /\
      (a:num) * (b:num) DIV (a:num) <= (b:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIV_MUL_LE; LE_MULT_LCANCEL]),3,5;
      ?(n':num). (a:num) * (n:num) <= (n':num) /\ (n':num) <= (b:num) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a * (b DIV a)")),3,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),3,5,7;
    (a:num) * (n:num) <= (b:num) ==> (n:num) <= (b:num) DIV (a:num) [8]
    proof
      assume (a:num) * (n:num) <= (b:num) [9];
      (a:num) * (n:num) <=
      (b:num) DIV (a:num) * (a:num) + (b:num) MOD (a:num) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVISION]),3,9;
      (b:num) MOD (a:num) < (a:num) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [DIVISION]),3,9;
      (b:num) DIV (a:num) * (a:num) + (b:num) MOD (a:num) <
      (a:num) * ((b:num) DIV (a:num) + 1) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LEFT_ADD_DISTRIB; MULT_SYM; MULT_CLAUSES; LT_ADD_LCANCEL]),3,9,11;
      (a:num) * (n:num) <=
      (b:num) DIV (a:num) * (a:num) + (b:num) MOD (a:num) /\
      (b:num) DIV (a:num) * (a:num) + (b:num) MOD (a:num) <
      (a:num) * ((b:num) DIV (a:num) + 1) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,9,10,12;
      ?(n':num).
          (a:num) * (n:num) <= (n':num) /\
          (n':num) < (a:num) * ((b:num) DIV (a:num) + 1) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(b DIV a) * a + b MOD a")),3,9,13;
      (a:num) * (n:num) < (a:num) * ((b:num) DIV (a:num) + 1) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LET_TRANS),3,9,14;
      (a:num) * (n:num) < (a:num) * ((b:num) DIV (a:num) + 1)
      ==> (n:num) <= (b:num) DIV (a:num) [16]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LT_MULT_LCANCEL; GSYM ADD1; LT_SUC_LE]),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "a * n < a * (b DIV a + 1)") MP_TAC),3,9,15,16;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RDIV_LT_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (b DIV a < n <=> b < a * n)`,
  ("@binding:arith.ml:1332:4:RDIV_LT_EQ:0", {miz|!(a:num) (b:num) (n:num).
    ~((a:num) = 0)
    ==> ((b:num) DIV (a:num) < (n:num)) = ((b:num) < (a:num) * (n:num)) [1] by SIMP_TAC [GSYM NOT_LE; LE_RDIV_EQ];
|miz}));;

let LE_LDIV_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (b DIV a <= n <=> b < a * (n + 1))`,
  ("@binding:arith.ml:1336:4:LE_LDIV_EQ:0", {miz|!(a:num) (b:num) (n:num).
    ~((a:num) = 0)
    ==> ((b:num) DIV (a:num) <= (n:num)) =
        ((b:num) < (a:num) * ((n:num) + 1)) [1]
proof
  !(b:num) (a:num) (n:num).
      ~((a:num) = 0)
      ==> ((b:num) DIV (a:num) <= (n:num)) =
          ((b:num) < (a:num) * ((n:num) + 1)) [2]
  proof
    let b a n be num;
    assume ~((a:num) = 0) [3];
    ~((a:num) * (SUC:num->num) (n:num) <= (b:num)) =
    ((b:num) < (a:num) * ((n:num) + 1)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_LT; NOT_LE; ADD1]),3;
    ~((SUC:num->num) (n:num) <= (b:num) DIV (a:num)) =
    ((b:num) < (a:num) * ((n:num) + 1)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ]),3,4;
    ~((n:num) < (b:num) DIV (a:num)) =
    ((b:num) < (a:num) * ((n:num) + 1)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM LE_SUC_LT]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM NOT_LT]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LDIV_LT_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (n < b DIV a <=> a * (n + 1) <= b)`,
  ("@binding:arith.ml:1342:4:LDIV_LT_EQ:0", {miz|!(a:num) (b:num) (n:num).
    ~((a:num) = 0)
    ==> ((n:num) < (b:num) DIV (a:num)) =
        ((a:num) * ((n:num) + 1) <= (b:num)) [1] by SIMP_TAC [GSYM NOT_LE; LE_LDIV_EQ];
|miz}));;

let LE_LDIV = Miz3_inline.prove
 (`!a b n. ~(a = 0) /\ b <= a * n ==> b DIV a <= n`,
  ("@binding:arith.ml:1346:4:LE_LDIV:0", {miz|!(a:num) (b:num) (n:num).
    ~((a:num) = 0) /\ (b:num) <= (a:num) * (n:num)
    ==> (b:num) DIV (a:num) <= (n:num) [1]
proof
  !(a:num) (b:num) (n:num).
      ~((a:num) = 0) /\ (b:num) <= (a:num) * (n:num)
      ==> (b:num) < (a:num) * (n:num) + (a:num) [2]
    by MESON_TAC [LT_ADD; LT_NZ; LET_TRANS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_LDIV_EQ; LEFT_ADD_DISTRIB; MULT_CLAUSES]),2;
|miz}));;

let DIV_MONO = Miz3_inline.prove
 (`!m n p. m <= n ==> m DIV p <= n DIV p`,
  ("@binding:arith.ml:1351:4:DIV_MONO:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) ==> (m:num) DIV (p:num) <= (n:num) DIV (p:num) [1]
proof
  let m n p be num;
  assume (m:num) <= (n:num) [2];
  (p:num) = 0 ==> (m:num) DIV (p:num) <= (n:num) DIV (p:num) [3]
  proof
    assume (p:num) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIV_ZERO; LE_REFL]),2,4;
  ~((p:num) = 0) ==> (m:num) DIV (p:num) <= (n:num) DIV (p:num) [5]
  proof
    assume ~((p:num) = 0) [6];
    !(k:num).
        (p:num) * (k:num) <= (m:num) ==> (p:num) * (k:num) <= (n:num) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_TRANS]),2,6;
    !(k:num).
        (k:num) <= (m:num) DIV (p:num)
        ==> (k:num) <= (n:num) DIV (p:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ]),2,6,7;
    (m:num) DIV (p:num) <= (n:num) DIV (p:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_REFL] (parse_term "(!k:num. k <= a ==> k <= b) ==> a <= b"))),2,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIV_ZERO; LE_REFL]),2,6,9;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,3,5;
|miz}));;

let DIV_MONO_LT = Miz3_inline.prove
 (`!m n p. ~(p = 0) /\ m + p <= n ==> m DIV p < n DIV p`,
  ("@binding:arith.ml:1358:4:DIV_MONO_LT:0", {miz|!(m:num) (n:num) (p:num).
    ~((p:num) = 0) /\ (m:num) + (p:num) <= (n:num)
    ==> (m:num) DIV (p:num) < (n:num) DIV (p:num) [1]
proof
  !(m:num) (n:num) (p:num).
      (m:num) + (p:num) <= (n:num)
      ==> ~((p:num) = 0)
      ==> (m:num) DIV (p:num) < (n:num) DIV (p:num) [2]
  proof
    let m n p be num;
    assume (m:num) + (p:num) <= (n:num) [3];
    assume ~((p:num) = 0) [4];
    !(k:num).
        (p:num) * (k:num) <= (m:num)
        ==> (p:num) * (k:num) + (p:num) <= (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_REFL; LE_TRANS; LE_ADD2; ADD_SYM]),4,3;
    !(k:num).
        (k:num) <= (m:num) DIV (p:num)
        ==> (k:num) + 1 <= (n:num) DIV (p:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ; LEFT_ADD_DISTRIB; MULT_CLAUSES]),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [ADD1; LE_SUC_LT; LE_REFL]
     (parse_term "(!k:num. k <= a ==> k + 1 <= b) ==> a < b"))),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIV_EQ_0 = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> ((m DIV n = 0) <=> m < n)`,
  ("@binding:arith.ml:1365:4:DIV_EQ_0:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0) ==> ((m:num) DIV (n:num) = 0) = ((m:num) < (n:num)) [1]
proof
  !(m:num) (n:num).
      (m:num) DIV (n:num) = 0 ==> ~((n:num) = 0) ==> (m:num) < (n:num) [2]
  proof
    let m n be num;
    assume (m:num) DIV (n:num) = 0 [3];
    assume ~((n:num) = 0) [4];
    (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) < (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVISION]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) SUBST1_TAC CONJUNCT1) (SPEC (parse_term "m:num")))
     (MATCH_MP DIVISION))),4,3,5;
  !(m:num) (n:num).
      (m:num) < (n:num) ==> ~((n:num) = 0) ==> (m:num) DIV (n:num) = 0 [6]
  proof
    let m n be num;
    assume (m:num) < (n:num) [7];
    assume ~((n:num) = 0) [8];
    (m:num) = 0 * (n:num) + (m:num) /\ (m:num) < (n:num) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),8,7;
    ?(r:num). (m:num) = 0 * (n:num) + (r:num) /\ (r:num) < (n:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m:num")),8,7,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),8,7,10;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ STRIP_TAC EQ_TAC)),2,6;
|miz}));;

let MOD_DIV_EQ_0 = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> (m MOD n) DIV n = 0`,
  ("@binding:arith.ml:1373:4:MOD_DIV_EQ_0:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0) ==> ((m:num) MOD (n:num)) DIV (n:num) = 0 [1]
proof
  let m n be num;
qed by DISCH_THEN (fun th -> IMP_REWRITE_TAC [th; DIV_EQ_0; MOD_LT_EQ]);
|miz}));;

let MOD_EQ_0 = Miz3_inline.prove
 (`!m n. (m MOD n = 0) <=> ?q. m = q * n`,
  ("@binding:arith.ml:1378:4:MOD_EQ_0:0", {miz|!(m:num) (n:num).
    ((m:num) MOD (n:num) = 0) = (?(q:num). (m:num) = (q:num) * (n:num)) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> ((m:num) MOD (n:num) = 0) =
      (?(q:num). (m:num) = (q:num) * (n:num)) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO]),3;
  ~((n:num) = 0)
  ==> ((m:num) MOD (n:num) = 0) =
      (?(q:num). (m:num) = (q:num) * (n:num)) [4]
  proof
    assume ~((n:num) = 0) [5];
    (m:num) MOD (n:num) = 0 ==> (?(q:num). (m:num) = (q:num) * (n:num)) [6]
    proof
      assume (m:num) MOD (n:num) = 0 [7];
      ?(q:num). (m:num) DIV (n:num) * (n:num) = (q:num) * (n:num) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,7;
      ?(q:num).
          (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) =
          (q:num) * (n:num) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVISION]),5,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) SUBST1_TAC CONJUNCT1) (SPEC (parse_term "m:num")))
     (MATCH_MP DIVISION))),5,7,9;
    !(q:num). (m:num) = (q:num) * (n:num) ==> (m:num) MOD (n:num) = 0 [10]
    proof
      let q be num;
      assume (m:num) = (q:num) * (n:num) [11];
      ?(q':num). (n:num) * (q:num) = (n:num) * (q':num) /\ 0 < (n:num) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NOT_LE; CONJUNCT1 LE]),5,11;
      ?(q:num). (m:num) = (q:num) * (n:num) + 0 /\ 0 < (n:num) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ADD_CLAUSES; MULT_AC]),5,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MOD_UNIQ),5,11,13;
    ((m:num) MOD (n:num) = 0) = (?(q:num). (m:num) = (q:num) * (n:num)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT (orelse_ STRIP_TAC EQ_TAC)),5,6,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO]),5,14;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let DIV_EQ_SELF = Miz3_inline.prove
 (`!m n. m DIV n = m <=> m = 0 \/ n = 1`,
  ("@binding:arith.ml:1388:4:DIV_EQ_SELF:0", {miz|!(m:num) (n:num).
    ((m:num) DIV (n:num) = (m:num)) = ((m:num) = 0 \/ (n:num) = 1) [1]
proof
  let m n be num;
  (m:num) = 0
  ==> ((m:num) DIV (n:num) = (m:num)) = ((m:num) = 0 \/ (n:num) = 1) [2]
  proof
    assume (m:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIV_0]),3;
  ~((m:num) = 0)
  ==> ((m:num) DIV (n:num) = (m:num)) = ((m:num) = 0 \/ (n:num) = 1) [4]
  proof
    assume ~((m:num) = 0) [5];
    (n:num) = 1 ==> ((m:num) DIV (n:num) = (m:num)) = (n:num) = 1 [6]
    proof
      assume (n:num) = 1 [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIV_1]),5,7;
    ~((n:num) = 1) ==> ((m:num) DIV (n:num) = (m:num)) = (n:num) = 1 [8]
    proof
      assume ~((n:num) = 1) [9];
      (n:num) = 0 ==> ~((m:num) DIV (n:num) = (m:num)) [10]
      proof
        assume (n:num) = 0 [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [DIV_ZERO]),5,9,11;
      ~((n:num) = 0) ==> ~((m:num) DIV (n:num) = (m:num)) [12]
      proof
        assume ~((n:num) = 0) [13];
        ~((n:num) = (SUC:num->num) 0 \/ (n:num) = 0) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM ONE]),5,9,13;
        1 < (n:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LE; ONE; LE]),5,9,13,14;
        1 * (m:num) < (n:num) * (m:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),5,9,13,15;
        (m:num) < (n:num) * (m:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))]),5,9,13,16;
        (m:num) DIV (n:num) < (m:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [RDIV_LT_EQ]),5,9,13,17;
        ~((m:num) DIV (n:num) = (m:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LT_IMP_NE),5,9,13,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [DIV_ZERO]),5,9,13,19;
      ~((m:num) DIV (n:num) = (m:num)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,9,10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIV_1]),5,9,20;
    ((m:num) DIV (n:num) = (m:num)) = (n:num) = 1 [21]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DIV_0]),5,21;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),2,4;
|miz}));;

let MOD_REFL = Miz3_inline.prove
 (`!n. n MOD n = 0`,
  ("@binding:arith.ml:1398:4:MOD_REFL:0", {miz|!(n:num). (n:num) MOD (n:num) = 0 [1]
proof
  !(n:num). ?(q:num). (n:num) = (q:num) * (n:num) [2]
    by MESON_TAC [MULT_CLAUSES];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MOD_EQ_0]),2;
|miz}));;

let EVEN_MOD = Miz3_inline.prove
 (`!n. EVEN(n) <=> n MOD 2 = 0`,
  ("@binding:arith.ml:1402:4:EVEN_MOD:0", {miz|!(n:num). (EVEN:num->bool) (n:num) = (n:num) MOD 2 = 0 [1]
proof
  !(n:num).
      (?(m:num). (n:num) = 2 * (m:num)) =
      (?(q:num). (n:num) = (q:num) * 2) [2] by MESON_TAC [MULT_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN_EXISTS; MOD_EQ_0]),2;
|miz}));;

let ODD_MOD = Miz3_inline.prove
 (`!n. ODD(n) <=> n MOD 2 = 1`,
  ("@binding:arith.ml:1406:4:ODD_MOD:0", {miz|!(n:num). (ODD:num->bool) (n:num) = (n:num) MOD 2 = 1 [1]
proof
  let n be num;
  (n:num) MOD 2 < 2 [2] by SIMP_TAC [DIVISION; TWO; NOT_SUC];
  !(n:num).
      (n:num) = (SUC:num->num) 0 \/ (n:num) = 0
      ==> ~((n:num) = 0) = (n:num) = (SUC:num->num) 0 [3]
    by MESON_TAC [NOT_SUC];
  !(n:num). (n:num) < 2 ==> ~((n:num) = 0) = (n:num) = 1 [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TWO; ONE; LT]),3;
  (n:num) MOD 2 < 2 ==> ~((n:num) MOD 2 = 0) = (n:num) MOD 2 = 1 [5]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n MOD 2"), (parse_term "n:num"))),4;
  ~((n:num) MOD 2 = 0) = (n:num) MOD 2 = 1 [6]
    by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "n MOD 2 < 2") MP_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_EVEN; EVEN_MOD]),6;
|miz}));;

let MOD_2_CASES = Miz3_inline.prove
 (`!n. n MOD 2 = if EVEN n then 0 else 1`,
  ("@binding:arith.ml:1414:4:MOD_2_CASES:0", {miz|!(n:num). (n:num) MOD 2 = (if (EVEN:num->bool) (n:num) then 0 else 1) [1] by MESON_TAC [EVEN_MOD; ODD_MOD; NOT_ODD];
|miz}));;

let EVEN_MOD_EVEN = Miz3_inline.prove
 (`!m n. EVEN n ==> (EVEN(m MOD n) <=> EVEN m)`,
  ("@binding:arith.ml:1418:4:EVEN_MOD_EVEN:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (EVEN:num->bool) ((m:num) MOD (n:num)) =
        (EVEN:num->bool) (m:num) [1]
proof
  !(n:num) (m:num).
      (EVEN:num->bool) (n:num)
      ==> (EVEN:num->bool) ((m:num) MOD (n:num)) =
          (EVEN:num->bool) (m:num) [2]
  proof
    let n m be num;
    assume (EVEN:num->bool) (n:num) [3];
    ((m:num) MOD (n:num) MOD 2 = 0) = (m:num) MOD 2 = 0 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [MOD_EVEN_2]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EVEN_MOD]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ODD_MOD_EVEN = Miz3_inline.prove
 (`!m n. EVEN n ==> (ODD(m MOD n) <=> ODD m)`,
  ("@binding:arith.ml:1423:4:ODD_MOD_EVEN:0", {miz|!(m:num) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (ODD:num->bool) ((m:num) MOD (n:num)) = (ODD:num->bool) (m:num) [1] by SIMP_TAC [GSYM NOT_EVEN; EVEN_MOD_EVEN];
|miz}));;

let HALF_DOUBLE = Miz3_inline.prove
 (`(!n. (2 * n) DIV 2 = n) /\ (!n. (n * 2) DIV 2 = n)`,
  ("@binding:arith.ml:1427:4:HALF_DOUBLE:0", {miz|(!(n:num). (2 * (n:num)) DIV 2 = (n:num)) /\
(!(n:num). ((n:num) * 2) DIV 2 = (n:num)) [1]
proof
  (!(n:num). (2 * (n:num)) DIV 2 = (n:num)) /\
  (!(n:num). (2 * (n:num)) DIV 2 = (n:num)) [2]
    by SIMP_TAC [DIV_MULT; TWO; NOT_SUC];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),2;
|miz}));;

let DOUBLE_HALF = Miz3_inline.prove
 (`(!n. EVEN n ==> 2 * n DIV 2 = n) /\
   (!n. EVEN n ==> n DIV 2 * 2 = n)`,
  ("@binding:arith.ml:1432:4:DOUBLE_HALF:0", {miz|(!(n:num). (EVEN:num->bool) (n:num) ==> 2 * (n:num) DIV 2 = (n:num)) /\
(!(n:num). (EVEN:num->bool) (n:num) ==> (n:num) DIV 2 * 2 = (n:num)) [1]
proof
  !(n:num) (m:num). (n:num) = 2 * (m:num) ==> (m:num) * 2 = 2 * (m:num) [2]
    by REWRITE_TAC [MULT_SYM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; HALF_DOUBLE]),2;
|miz}));;

let MOD_MULT_RMOD = Miz3_inline.prove
 (`!m n p. (m * (p MOD n)) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1438:4:MOD_MULT_RMOD:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) * (p:num) MOD (n:num)) MOD (n:num) =
    ((m:num) * (p:num)) MOD (n:num) [1]
proof
  !(m:num) (p:num) (n:num).
      ((m:num) * (p:num) MOD (n:num)) MOD (n:num) =
      ((m:num) * (p:num)) MOD (n:num) [2]
  proof
    let m p n be num;
    (n:num) = 0
    ==> ((m:num) * (p:num) MOD (n:num)) MOD (n:num) =
        ((m:num) * (p:num)) MOD (n:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> ((m:num) * (p:num) MOD (n:num)) MOD (n:num) =
        ((m:num) * (p:num)) MOD (n:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (p:num) = (p:num) DIV (n:num) * (n:num) + (p:num) MOD (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVISION]),6;
      (p:num) = (p:num) MOD (n:num) + (p:num) DIV (n:num) * (n:num) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6,7;
      (m:num) = 0 \/
      (p:num) = (p:num) MOD (n:num) + (p:num) DIV (n:num) * (n:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),6,8;
      (m:num) * (p:num) =
      (m:num) * ((p:num) MOD (n:num) + (p:num) DIV (n:num) * (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EQ_MULT_LCANCEL]),6,9;
      (m:num) * (p:num) =
      (m:num) * (p:num) MOD (n:num) +
      ((m:num) * (p:num) DIV (n:num)) * (n:num) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM MULT_ASSOC; GSYM LEFT_ADD_DISTRIB]),6,10;
      ?(q:num).
          (m:num) * (p:num) =
          (m:num) * (p:num) MOD (n:num) + (q:num) * (n:num) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "m * p DIV n")),6,11;
      ((m:num) * (p:num)) MOD (n:num) =
      ((m:num) * (p:num) MOD (n:num)) MOD (n:num) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_EQ),6,12;
      ((m:num) * (p:num) MOD (n:num)) MOD (n:num) =
      ((m:num) * (p:num)) MOD (n:num) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),6,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO]),6,14;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_MULT_LMOD = Miz3_inline.prove
 (`!m n p. ((m MOD n) * p) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1446:4:MOD_MULT_LMOD:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) MOD (n:num) * (p:num)) MOD (n:num) =
    ((m:num) * (p:num)) MOD (n:num) [1]
proof
  !(m:num) (n:num) (p:num).
      ((p:num) * (m:num) MOD (n:num)) MOD (n:num) =
      ((p:num) * (m:num)) MOD (n:num) [2] by SIMP_TAC [MOD_MULT_RMOD];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),2;
|miz}));;

let MOD_MULT_MOD2 = Miz3_inline.prove
 (`!m n p. ((m MOD n) * (p MOD n)) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1450:4:MOD_MULT_MOD2:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) MOD (n:num) * (p:num) MOD (n:num)) MOD (n:num) =
    ((m:num) * (p:num)) MOD (n:num) [1] by SIMP_TAC [MOD_MULT_RMOD; MOD_MULT_LMOD];
|miz}));;

let MOD_EXP_MOD = Miz3_inline.prove
 (`!m n p. ((m MOD n) EXP p) MOD n = (m EXP p) MOD n`,
  ("@binding:arith.ml:1454:4:MOD_EXP_MOD:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
    (m:num) EXP (p:num) MOD (n:num) [1]
proof
  !(m:num) (p:num) (n:num).
      ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
      (m:num) EXP (p:num) MOD (n:num) [2]
  proof
    let m p n be num;
    (n:num) = 0
    ==> ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
        (m:num) EXP (p:num) MOD (n:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO]),4;
    ~((n:num) = 0)
    ==> ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
        (m:num) EXP (p:num) MOD (n:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      ((m:num) MOD (n:num)) EXP 0 MOD (n:num) =
      (m:num) EXP 0 MOD (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP]),6;
      !(p:num).
          ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
          (m:num) EXP (p:num) MOD (n:num)
          ==> ((m:num) MOD (n:num)) EXP (SUC:num->num) (p:num) MOD
              (n:num) =
              (m:num) EXP (SUC:num->num) (p:num) MOD (n:num) [8]
      proof
        let p be num;
        assume ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
               (m:num) EXP (p:num) MOD (n:num) [9];
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num)) MOD (n:num) =
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num)) MOD
        (n:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MOD_MULT_RMOD]),6,9;
        ((m:num) * (m:num) EXP (p:num) MOD (n:num)) MOD (n:num) =
        ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MOD_MULT_RMOD]),6,9;
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num)) MOD
        (n:num) =
        ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,9,11;
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num)) MOD (n:num) =
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num)) MOD
        (n:num) /\
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num)) MOD
        (n:num) =
        ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,9,10,12;
        ?(y:num).
            ((m:num) * ((m:num) MOD (n:num)) EXP (p:num)) MOD (n:num) =
            (y:num) /\
            (y:num) = ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(m * ((m MOD n) EXP p) MOD n) MOD n")),6,9,13;
        ((m:num) * ((m:num) MOD (n:num)) EXP (p:num)) MOD (n:num) =
        ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,9,14;
        ((m:num) MOD (n:num) * ((m:num) MOD (n:num)) EXP (p:num)) MOD
        (n:num) =
        ((m:num) * (m:num) EXP (p:num)) MOD (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [MOD_MULT_LMOD]),6,9,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXP]),6,9,16;
      !(p:num).
          ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
          (m:num) EXP (p:num) MOD (n:num) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),6,7,8;
      ((m:num) MOD (n:num)) EXP (p:num) MOD (n:num) =
      (m:num) EXP (p:num) MOD (n:num) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "p:num"), (parse_term "p:num"))),6,17;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO]),6,18;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_MULT_ADD = Miz3_inline.prove
 (`(!m n p. (m * n + p) MOD n = p MOD n) /\
   (!m n p. (n * m + p) MOD n = p MOD n) /\
   (!m n p. (p + m * n) MOD n = p MOD n) /\
   (!m n p. (p + n * m) MOD n = p MOD n)`,
  ("@binding:arith.ml:1464:4:MOD_MULT_ADD:0", {miz|(!(m:num) (n:num) (p:num).
     ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num)) /\
(!(m:num) (n:num) (p:num).
     ((n:num) * (m:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num)) /\
(!(m:num) (n:num) (p:num).
     ((p:num) + (m:num) * (n:num)) MOD (n:num) = (p:num) MOD (n:num)) /\
(!(m:num) (n:num) (p:num).
     ((p:num) + (n:num) * (m:num)) MOD (n:num) = (p:num) MOD (n:num)) [1]
proof
  (!(m:num) (n:num) (p:num).
       ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num))
  ==> (!(m:num) (n:num) (p:num).
           ((n:num) * (m:num) + (p:num)) MOD (n:num) =
           (p:num) MOD (n:num)) /\
      (!(m:num) (n:num) (p:num).
           ((p:num) + (m:num) * (n:num)) MOD (n:num) =
           (p:num) MOD (n:num)) /\
      (!(m:num) (n:num) (p:num).
           ((p:num) + (n:num) * (m:num)) MOD (n:num) =
           (p:num) MOD (n:num)) [2] by SIMP_TAC [MULT_AC; ADD_AC];
  !(m:num) (p:num) (n:num).
      ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num) [3]
  proof
    let m p n be num;
    (n:num) = 0
    ==> ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num) [4]
    proof
      assume (n:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),5;
    ~((n:num) = 0)
    ==> ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num) [6]
    proof
      assume ~((n:num) = 0) [7];
      (m:num) * (n:num) + (p:num) =
      ((m:num) + (p:num) DIV (n:num)) * (n:num) + (p:num) MOD (n:num) /\
      (p:num) MOD (n:num) < (n:num) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; EQ_ADD_LCANCEL; DIVISION]),7;
      ?(q:num).
          (m:num) * (n:num) + (p:num) =
          (q:num) * (n:num) + (p:num) MOD (n:num) /\
          (p:num) MOD (n:num) < (n:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "m + p DIV n")),7,8;
      ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_UNIQ),7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES]),7,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,6;
  !(m:num) (n:num) (p:num).
      ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),3;
  ((!(m:num) (n:num) (p:num).
        ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num))
   ==> (!(m:num) (n:num) (p:num).
            ((n:num) * (m:num) + (p:num)) MOD (n:num) =
            (p:num) MOD (n:num)) /\
       (!(m:num) (n:num) (p:num).
            ((p:num) + (m:num) * (n:num)) MOD (n:num) =
            (p:num) MOD (n:num)) /\
       (!(m:num) (n:num) (p:num).
            ((p:num) + (n:num) * (m:num)) MOD (n:num) =
            (p:num) MOD (n:num))) /\
  (!(m:num) (n:num) (p:num).
       ((m:num) * (n:num) + (p:num)) MOD (n:num) = (p:num) MOD (n:num)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,11;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),12;
|miz}));;

let DIV_MULT_ADD = Miz3_inline.prove
 (`(!a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n) /\
   (!a b n. ~(n = 0) ==> (n * a + b) DIV n = a + b DIV n) /\
   (!a b n. ~(n = 0) ==> (b + a * n) DIV n = b DIV n + a) /\
   (!a b n. ~(n = 0) ==> (b + n * a) DIV n = b DIV n + a)`,
  ("@binding:arith.ml:1475:4:DIV_MULT_ADD:0", {miz|(!(a:num) (b:num) (n:num).
     ~((n:num) = 0)
     ==> ((a:num) * (n:num) + (b:num)) DIV (n:num) =
         (a:num) + (b:num) DIV (n:num)) /\
(!(a:num) (b:num) (n:num).
     ~((n:num) = 0)
     ==> ((n:num) * (a:num) + (b:num)) DIV (n:num) =
         (a:num) + (b:num) DIV (n:num)) /\
(!(a:num) (b:num) (n:num).
     ~((n:num) = 0)
     ==> ((b:num) + (a:num) * (n:num)) DIV (n:num) =
         (b:num) DIV (n:num) + (a:num)) /\
(!(a:num) (b:num) (n:num).
     ~((n:num) = 0)
     ==> ((b:num) + (n:num) * (a:num)) DIV (n:num) =
         (b:num) DIV (n:num) + (a:num)) [1]
proof
  (!(a:num) (b:num) (n:num).
       ~((n:num) = 0)
       ==> ((a:num) * (n:num) + (b:num)) DIV (n:num) =
           (a:num) + (b:num) DIV (n:num))
  ==> (!(a:num) (b:num) (n:num).
           ~((n:num) = 0)
           ==> ((n:num) * (a:num) + (b:num)) DIV (n:num) =
               (a:num) + (b:num) DIV (n:num)) /\
      (!(a:num) (b:num) (n:num).
           ~((n:num) = 0)
           ==> ((b:num) + (a:num) * (n:num)) DIV (n:num) =
               (b:num) DIV (n:num) + (a:num)) /\
      (!(a:num) (b:num) (n:num).
           ~((n:num) = 0)
           ==> ((b:num) + (n:num) * (a:num)) DIV (n:num) =
               (b:num) DIV (n:num) + (a:num)) [2]
    by SIMP_TAC [MULT_AC; ADD_AC];
  !(a:num) (b:num) (n:num).
      ~((n:num) = 0)
      ==> ((a:num) * (n:num) + (b:num)) DIV (n:num) =
          (a:num) + (b:num) DIV (n:num) [3]
  proof
    let a b n be num;
    assume ~((n:num) = 0) [4];
    (a:num) * (n:num) + (b:num) =
    (a:num) * (n:num) +
    (b:num) DIV (n:num) * (n:num) +
    (b:num) MOD (n:num) /\
    (b:num) MOD (n:num) < (n:num) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVISION]),4;
    (a:num) * (n:num) + (b:num) =
    ((a:num) + (b:num) DIV (n:num)) * (n:num) + (b:num) MOD (n:num) /\
    (b:num) MOD (n:num) < (n:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC]),4,5;
    ?(r:num).
        (a:num) * (n:num) + (b:num) =
        ((a:num) + (b:num) DIV (n:num)) * (n:num) + (r:num) /\
        (r:num) < (n:num) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "b MOD n")),4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),4,7;
  ((!(a:num) (b:num) (n:num).
        ~((n:num) = 0)
        ==> ((a:num) * (n:num) + (b:num)) DIV (n:num) =
            (a:num) + (b:num) DIV (n:num))
   ==> (!(a:num) (b:num) (n:num).
            ~((n:num) = 0)
            ==> ((n:num) * (a:num) + (b:num)) DIV (n:num) =
                (a:num) + (b:num) DIV (n:num)) /\
       (!(a:num) (b:num) (n:num).
            ~((n:num) = 0)
            ==> ((b:num) + (a:num) * (n:num)) DIV (n:num) =
                (b:num) DIV (n:num) + (a:num)) /\
       (!(a:num) (b:num) (n:num).
            ~((n:num) = 0)
            ==> ((b:num) + (n:num) * (a:num)) DIV (n:num) =
                (b:num) DIV (n:num) + (a:num))) /\
  (!(a:num) (b:num) (n:num).
       ~((n:num) = 0)
       ==> ((a:num) * (n:num) + (b:num)) DIV (n:num) =
           (a:num) + (b:num) DIV (n:num)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q"))),8;
|miz}));;

let MOD_ADD_MOD = Miz3_inline.prove
 (`!a b n. (a MOD n + b MOD n) MOD n = (a + b) MOD n`,
  ("@binding:arith.ml:1486:4:MOD_ADD_MOD:0", {miz|!(a:num) (b:num) (n:num).
    ((a:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) =
    ((a:num) + (b:num)) MOD (n:num) [1]
proof
  let a b n be num;
  (n:num) = 0
  ==> ((a:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) =
      ((a:num) + (b:num)) MOD (n:num) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO]),3;
  ~((n:num) = 0)
  ==> ((a:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) =
      ((a:num) + (b:num)) MOD (n:num) [4]
  proof
    assume ~((n:num) = 0) [5];
    (a:num) = (a:num) DIV (n:num) * (n:num) + (a:num) MOD (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVISION]),5;
    (b:num) = (b:num) DIV (n:num) * (n:num) + (b:num) MOD (n:num) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVISION]),5;
    (a:num) + (b:num) =
    ((a:num) DIV (n:num) * (n:num) + (a:num) MOD (n:num)) +
    (b:num) DIV (n:num) * (n:num) +
    (b:num) MOD (n:num) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),5,6,7;
    (a:num) + (b:num) =
    ((a:num) MOD (n:num) + (b:num) MOD (n:num)) +
    (a:num) DIV (n:num) * (n:num) +
    (b:num) DIV (n:num) * (n:num) [9] by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC (parse_term "(a + b) + (c + d) = (c + a) + (d + b)")]),5,8;
    (a:num) + (b:num) =
    ((a:num) MOD (n:num) + (b:num) MOD (n:num)) +
    ((a:num) DIV (n:num) + (b:num) DIV (n:num)) * (n:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB]),5,9;
    ?(q:num).
        (a:num) + (b:num) =
        ((a:num) MOD (n:num) + (b:num) MOD (n:num)) + (q:num) * (n:num) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "a DIV n + b DIV n")),5,10;
    ((a:num) + (b:num)) MOD (n:num) =
    ((a:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_EQ),5,11;
    ((a:num) MOD (n:num) + (b:num) MOD (n:num)) MOD (n:num) =
    ((a:num) + (b:num)) MOD (n:num) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),5,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO]),5,13;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let DIV_ADD_MOD = Miz3_inline.prove
 (`!a b n. ~(n = 0)
           ==> (((a + b) MOD n = a MOD n + b MOD n) <=>
                ((a + b) DIV n = a DIV n + b DIV n))`,
  ("@binding:arith.ml:1495:4:DIV_ADD_MOD:0", {miz|!(a:num) (b:num) (n:num).
    ~((n:num) = 0)
    ==> (((a:num) + (b:num)) MOD (n:num) =
         (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
        ((a:num) + (b:num)) DIV (n:num) =
        (a:num) DIV (n:num) + (b:num) DIV (n:num) [1]
proof
  let a b n be num;
  assume ~((n:num) = 0) [2];
  ((a:num) + (b:num)) MOD (n:num) =
  (a:num) MOD (n:num) + (b:num) MOD (n:num)
  ==> ((a:num) DIV (n:num) + (b:num) DIV (n:num)) * (n:num) +
      (a:num) MOD (n:num) +
      (b:num) MOD (n:num) =
      ((a:num) + (b:num)) DIV (n:num) * (n:num) +
      ((a:num) + (b:num)) MOD (n:num)
  ==> ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [3]
  proof
    assume ((a:num) + (b:num)) MOD (n:num) =
           (a:num) MOD (n:num) + (b:num) MOD (n:num) [4];
    (a:num) DIV (n:num) + (b:num) DIV (n:num) =
    ((a:num) + (b:num)) DIV (n:num)
    ==> ((a:num) + (b:num)) DIV (n:num) =
        (a:num) DIV (n:num) + (b:num) DIV (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EQ_SYM_EQ]),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EQ_ADD_RCANCEL; EQ_ADD_LCANCEL; EQ_MULT_RCANCEL]),2,4,5;
  ((a:num) + (b:num)) DIV (n:num) =
  (a:num) DIV (n:num) + (b:num) DIV (n:num)
  ==> ((a:num) DIV (n:num) + (b:num) DIV (n:num)) * (n:num) +
      (a:num) MOD (n:num) +
      (b:num) MOD (n:num) =
      ((a:num) + (b:num)) DIV (n:num) * (n:num) +
      ((a:num) + (b:num)) MOD (n:num)
  ==> ((a:num) + (b:num)) MOD (n:num) =
      (a:num) MOD (n:num) + (b:num) MOD (n:num) [6]
  proof
    assume ((a:num) + (b:num)) DIV (n:num) =
           (a:num) DIV (n:num) + (b:num) DIV (n:num) [7];
    (a:num) MOD (n:num) + (b:num) MOD (n:num) =
    ((a:num) + (b:num)) MOD (n:num)
    ==> ((a:num) + (b:num)) MOD (n:num) =
        (a:num) MOD (n:num) + (b:num) MOD (n:num) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EQ_SYM_EQ]),2,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EQ_ADD_RCANCEL; EQ_ADD_LCANCEL; EQ_MULT_RCANCEL]),2,7,8;
  ((a:num) DIV (n:num) + (b:num) DIV (n:num)) * (n:num) +
  (a:num) MOD (n:num) +
  (b:num) MOD (n:num) =
  ((a:num) + (b:num)) DIV (n:num) * (n:num) +
  ((a:num) + (b:num)) MOD (n:num)
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [9]
    by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (fun th -> then_ (then_ EQ_TAC DISCH_TAC) (MP_TAC th))),2,3,6;
  ((a:num) DIV (n:num) * (n:num) + (b:num) DIV (n:num) * (n:num)) +
  (a:num) MOD (n:num) +
  (b:num) MOD (n:num) =
  ((a:num) + (b:num)) DIV (n:num) * (n:num) +
  ((a:num) + (b:num)) MOD (n:num)
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB]),2,9;
  ((a:num) DIV (n:num) * (n:num) + (a:num) MOD (n:num)) +
  (b:num) DIV (n:num) * (n:num) +
  (b:num) MOD (n:num) =
  ((a:num) + (b:num)) DIV (n:num) * (n:num) +
  ((a:num) + (b:num)) MOD (n:num)
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [11] by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [AC ADD_AC (parse_term "(a + b) + c + d = (a + c) + (b + d)")]),2,10;
  (a:num) + (b:num) =
  ((a:num) DIV (n:num) * (n:num) + (a:num) MOD (n:num)) +
  (b:num) DIV (n:num) * (n:num) +
  (b:num) MOD (n:num)
  ==> (a:num) + (b:num) =
      ((a:num) + (b:num)) DIV (n:num) * (n:num) +
      ((a:num) + (b:num)) MOD (n:num)
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [th])),2,11;
  (b:num) = (b:num) DIV (n:num) * (n:num) + (b:num) MOD (n:num)
  ==> (a:num) = (a:num) DIV (n:num) * (n:num) + (a:num) MOD (n:num)
  ==> (a:num) + (b:num) =
      ((a:num) + (b:num)) DIV (n:num) * (n:num) +
      ((a:num) + (b:num)) MOD (n:num)
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th1 ->
     DISCH_THEN
       (fun th2 -> MP_TAC (MK_COMB ((AP_TERM (parse_term "(+)") th2), th1))))),2,12;
  (!(m:num).
       (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
       (m:num) MOD (n:num) < (n:num))
  ==> (((a:num) + (b:num)) MOD (n:num) =
       (a:num) MOD (n:num) + (b:num) MOD (n:num)) =
      ((a:num) + (b:num)) DIV (n:num) =
      (a:num) DIV (n:num) + (b:num) DIV (n:num) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     MAP_EVERY ((o) ((o) MP_TAC CONJUNCT1) (C SPEC th))
       [parse_term "a + b:num"; parse_term "a:num"; parse_term "b:num"])),2,13;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION))),2,14;
|miz}));;

let MOD_ADD_EQ_EQ = Miz3_inline.prove
 (`!n x y. (x + y) MOD n = x MOD n + y MOD n <=>
           n = 0 \/ x MOD n + y MOD n < n`,
  ("@binding:arith.ml:1511:4:MOD_ADD_EQ_EQ:0", {miz|!(n:num) (x:num) (y:num).
    (((x:num) + (y:num)) MOD (n:num) =
     (x:num) MOD (n:num) + (y:num) MOD (n:num)) =
    ((n:num) = 0 \/
     (x:num) MOD (n:num) + (y:num) MOD (n:num) < (n:num)) [1] by MESON_TAC [MOD_ZERO; MOD_EQ_SELF; MOD_ADD_MOD];
|miz}));;

let DIV_ADD_EQ_EQ = Miz3_inline.prove
 (`!n x y. (x + y) DIV n = x DIV n + y DIV n <=>
           n = 0 \/ x MOD n + y MOD n < n`,
  ("@binding:arith.ml:1516:4:DIV_ADD_EQ_EQ:0", {miz|!(n:num) (x:num) (y:num).
    (((x:num) + (y:num)) DIV (n:num) =
     (x:num) DIV (n:num) + (y:num) DIV (n:num)) =
    ((n:num) = 0 \/
     (x:num) MOD (n:num) + (y:num) MOD (n:num) < (n:num)) [1] by METIS_TAC [DIV_ZERO; ADD_CLAUSES; DIV_ADD_MOD; MOD_ADD_EQ_EQ];
|miz}));;

let DIV_ADD_EQ = Miz3_inline.prove
 (`!n x y. x MOD n + y MOD n < n ==> (x + y) DIV n = x DIV n + y DIV n`,
  ("@binding:arith.ml:1521:4:DIV_ADD_EQ:0", {miz|!(n:num) (x:num) (y:num).
    (x:num) MOD (n:num) + (y:num) MOD (n:num) < (n:num)
    ==> ((x:num) + (y:num)) DIV (n:num) =
        (x:num) DIV (n:num) + (y:num) DIV (n:num) [1] by SIMP_TAC [DIV_ADD_EQ_EQ];
|miz}));;

let MOD_ADD_EQ = Miz3_inline.prove
 (`!n x y. x MOD n + y MOD n < n ==> (x + y) MOD n = x MOD n + y MOD n`,
  ("@binding:arith.ml:1525:4:MOD_ADD_EQ:0", {miz|!(n:num) (x:num) (y:num).
    (x:num) MOD (n:num) + (y:num) MOD (n:num) < (n:num)
    ==> ((x:num) + (y:num)) MOD (n:num) =
        (x:num) MOD (n:num) + (y:num) MOD (n:num) [1] by SIMP_TAC [MOD_ADD_EQ_EQ];
|miz}));;

let DIV_REFL = Miz3_inline.prove
 (`!n. ~(n = 0) ==> (n DIV n = 1)`,
  ("@binding:arith.ml:1529:4:DIV_REFL:0", {miz|!(n:num). ~((n:num) = 0) ==> (n:num) DIV (n:num) = 1 [1]
proof
  let n be num;
  assume ~((n:num) = 0) [2];
  ~(0 = 0) ==> 0 < 0 [3] by REWRITE_TAC [LT_0];
  !(n:num).
      (~((n:num) = 0) ==> 0 < (n:num))
      ==> ~((SUC:num->num) (n:num) = 0)
      ==> 0 < (SUC:num->num) (n:num) [4]
  proof
    let n be num;
    assume ~((n:num) = 0) ==> 0 < (n:num) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_0]),5;
  !(n:num). ~((n:num) = 0) ==> 0 < (n:num) [6]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  ~((n:num) = 0) ==> 0 < (n:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),6;
  0 < (n:num) [8] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),2,7;
  (n:num) = 1 * (n:num) + 0 /\ 0 < (n:num) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),2,8;
  ?(r:num). (n:num) = 1 * (n:num) + (r:num) /\ (r:num) < (n:num) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),2,9;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),2,10;
|miz}));;

let MOD_LE = Miz3_inline.prove
 (`!m n. m MOD n <= m`,
  ("@binding:arith.ml:1536:4:MOD_LE:0", {miz|!(m:num) (n:num). (m:num) MOD (n:num) <= (m:num) [1]
proof
  !(n:num) (m:num). (m:num) MOD (n:num) <= (m:num) [2]
  proof
    let n m be num;
    (n:num) = 0 ==> (m:num) MOD (n:num) <= (m:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO; LE_REFL]),4;
    ~((n:num) = 0) ==> (m:num) MOD (n:num) <= (m:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (m:num) MOD (n:num) <=
      (m:num) MOD (n:num) + (m:num) DIV (n:num) * (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_ADD]),6;
      (m:num) MOD (n:num) <=
      (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6,7;
      (m:num) MOD (n:num) <= (m:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP DIVISION th])),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO; LE_REFL]),6,9;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIV_MONO2 = Miz3_inline.prove
 (`!m n p. ~(p = 0) /\ p <= m ==> n DIV m <= n DIV p`,
  ("@binding:arith.ml:1544:4:DIV_MONO2:0", {miz|!(m:num) (n:num) (p:num).
    ~((p:num) = 0) /\ (p:num) <= (m:num)
    ==> (n:num) DIV (m:num) <= (n:num) DIV (p:num) [1]
proof
  !(m:num) (n:num) (p:num).
      (p:num) <= (m:num)
      ==> ~((p:num) = 0)
      ==> (n:num) DIV (m:num) <= (n:num) DIV (p:num) [2]
  proof
    let m n p be num;
    assume (p:num) <= (m:num) [3];
    assume ~((p:num) = 0) [4];
    (~((m:num) = 0)
     ==> (n:num) = (n:num) DIV (m:num) * (m:num) + (n:num) MOD (m:num) /\
         (n:num) MOD (m:num) < (m:num))
    ==> (n:num) DIV (m:num) * (m:num) <= (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_ADD; LE]),4,3;
    (n:num) DIV (m:num) * (m:num) <= (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "m:num"] DIVISION)),4,3,5;
    (m:num) * (n:num) DIV (m:num) <= (n:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),4,3,6;
    (p:num) * (n:num) DIV (m:num) <= (m:num) * (n:num) DIV (m:num) /\
    (m:num) * (n:num) DIV (m:num) <= (n:num) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_RCANCEL]),4,3,7;
    ?(n':num).
        (p:num) * (n:num) DIV (m:num) <= (n':num) /\
        (n':num) <= (n:num) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m * n DIV m")),4,3,8;
    (p:num) * (n:num) DIV (m:num) <= (n:num) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ]),4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DIV_LE_EXCLUSION = Miz3_inline.prove
 (`!a b c d. ~(b = 0) /\ b * c < (a + 1) * d ==> c DIV d <= a DIV b`,
  ("@binding:arith.ml:1551:4:DIV_LE_EXCLUSION:0", {miz|!(a:num) (b:num) (c:num) (d:num).
    ~((b:num) = 0) /\ (b:num) * (c:num) < ((a:num) + 1) * (d:num)
    ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [1]
proof
  !(c:num) (d:num) (a:num) (b:num).
      ~((b:num) = 0) /\ (b:num) * (c:num) < ((a:num) + 1) * (d:num)
      ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [2]
  proof
    let c d a b be num;
    (d:num) = 0
    ==> ~((b:num) = 0) /\ (b:num) * (c:num) < ((a:num) + 1) * (d:num)
    ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [3]
    proof
      assume (d:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),4;
    ~((d:num) = 0)
    ==> ~((b:num) = 0) /\ (b:num) * (c:num) < ((a:num) + 1) * (d:num)
    ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [5]
    proof
      assume ~((d:num) = 0) [6];
      (b:num) * (c:num) < ((a:num) + 1) * (d:num)
      ==> ~((b:num) = 0)
      ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [7]
      proof
        assume (b:num) * (c:num) < ((a:num) + 1) * (d:num) [8];
        assume ~((b:num) = 0) [9];
        !(k:num).
            (k:num) <= (c:num) DIV (d:num)
            ==> (k:num) <= (a:num) DIV (b:num) [10]
        proof
          let k be num;
          (b:num) * (d:num) * (k:num) <= (b:num) * (c:num)
          ==> ((b:num) * (k:num)) * (d:num) < ((a:num) + 1) * (d:num) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LET_TRANS; MULT_AC]),6,9,8;
          (b:num) * (k:num) < (a:num) + 1
          ==> (b:num) * (k:num) <= (a:num) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [GSYM ADD1; LT_SUC_LE]),6,9,8;
          ((k:num) <= (c:num) DIV (d:num)
           ==> (b:num) * (d:num) * (k:num) <= (b:num) * (c:num)) /\
          (((b:num) * (k:num)) * (d:num) < ((a:num) + 1) * (d:num)
           ==> (k:num) <= (a:num) DIV (b:num)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LE_MULT_LCANCEL; LT_MULT_RCANCEL; LE_RDIV_EQ]),6,9,8,12;
          ((b:num) * (d:num) * (k:num) <= (b:num) * (c:num)
           ==> ((b:num) * (k:num)) * (d:num) < ((a:num) + 1) * (d:num))
          ==> (k:num) <= (c:num) DIV (d:num)
          ==> (k:num) <= (a:num) DIV (b:num) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_IMP),6,9,8,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "b * d * k <= b * c ==> (b * k) * d < (a + 1) * d")
  MP_TAC),6,9,8,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_REFL] (parse_term "(!k:num. k <= a ==> k <= b) ==> a <= b"))),6,9,8,10;
      ~((b:num) = 0) /\ (b:num) * (c:num) < ((a:num) + 1) * (d:num)
      ==> (c:num) DIV (d:num) <= (a:num) DIV (b:num) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),6,15;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "d = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let DIV_EQ_EXCLUSION = Miz3_inline.prove
 (`!a b c d.
        b * c < (a + 1) * d /\ a * d < (c + 1) * b ==> (a DIV b = c DIV d)`,
  ("@binding:arith.ml:1563:4:DIV_EQ_EXCLUSION:0", {miz|!(a:num) (b:num) (c:num) (d:num).
    (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
    (a:num) * (d:num) < ((c:num) + 1) * (b:num)
    ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [1]
proof
  let a b c d be num;
  (b:num) = 0
  ==> (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
      (a:num) * (d:num) < ((c:num) + 1) * (b:num)
  ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [2]
  proof
    assume (b:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),3;
  ~((b:num) = 0)
  ==> (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
      (a:num) * (d:num) < ((c:num) + 1) * (b:num)
  ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [4]
  proof
    assume ~((b:num) = 0) [5];
    (d:num) = 0
    ==> (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
        (a:num) * (d:num) < ((c:num) + 1) * (b:num)
    ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [6]
    proof
      assume (d:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),5,7;
    ~((d:num) = 0)
    ==> (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
        (a:num) * (d:num) < ((c:num) + 1) * (b:num)
    ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [8]
    proof
      assume ~((d:num) = 0) [9];
      (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
      (a:num) * (d:num) < ((c:num) + 1) * (b:num)
      ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MULT_SYM; LE_ANTISYM; DIV_LE_EXCLUSION]),5,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),5,9,10;
    (b:num) * (c:num) < ((a:num) + 1) * (d:num) /\
    (a:num) * (d:num) < ((c:num) + 1) * (b:num)
    ==> (a:num) DIV (b:num) = (c:num) DIV (d:num) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "d = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LT]),5,11;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b = 0")),2,4;
|miz}));;

let MULT_DIV_LE = Miz3_inline.prove
 (`!m n p. m * (n DIV p) <= (m * n) DIV p`,
  ("@binding:arith.ml:1571:4:MULT_DIV_LE:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) * (n:num) DIV (p:num) <= ((m:num) * (n:num)) DIV (p:num) [1]
proof
  let m n p be num;
  (p:num) = 0
  ==> (m:num) * (n:num) DIV (p:num) <= ((m:num) * (n:num)) DIV (p:num) [2]
  proof
    assume (p:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL; DIV_ZERO; MULT_CLAUSES]),3;
  ~((p:num) = 0)
  ==> (m:num) * (n:num) DIV (p:num) <= ((m:num) * (n:num)) DIV (p:num) [4]
  proof
    assume ~((p:num) = 0) [5];
    (p:num) * (m:num) * (n:num) DIV (p:num) <=
    (m:num) * (n:num) DIV (p:num) * (p:num) +
    (m:num) * (n:num) MOD (p:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_AC; LE_ADD]),5;
    (p:num) * (m:num) * (n:num) DIV (p:num) <=
    (m:num) * ((n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_ADD_DISTRIB]),5,6;
    (n:num) = (n:num) DIV (p:num) * (p:num) + (n:num) MOD (p:num) /\
    (n:num) MOD (p:num) < (p:num)
    ==> (p:num) * (m:num) * (n:num) DIV (p:num) <= (m:num) * (n:num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [CONJUNCT1 th])),5,7;
    (p:num) * (m:num) * (n:num) DIV (p:num) <= (m:num) * (n:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP DIVISION))),5,8;
    (m:num) * (n:num) DIV (p:num) <= ((m:num) * (n:num)) DIV (p:num) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ]),5,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LE_REFL; DIV_ZERO; MULT_CLAUSES]),5,10;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let DIV_DIV = Miz3_inline.prove
 (`!m n p. (m DIV n) DIV p = m DIV (n * p)`,
  ("@binding:arith.ml:1581:4:DIV_DIV:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) DIV (n:num) DIV (p:num) = (m:num) DIV ((n:num) * (p:num)) [1]
proof
  let m n p be num;
  (p:num) = 0
  ==> (m:num) DIV (n:num) DIV (p:num) = (m:num) DIV ((n:num) * (p:num)) [2]
  proof
    assume (p:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; DIV_ZERO]),3;
  ~((p:num) = 0)
  ==> (m:num) DIV (n:num) DIV (p:num) = (m:num) DIV ((n:num) * (p:num)) [4]
  proof
    assume ~((p:num) = 0) [5];
    (n:num) = 0
    ==> (m:num) DIV (n:num) DIV (p:num) =
        (m:num) DIV ((n:num) * (p:num)) [6]
    proof
      assume (n:num) = 0 [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [DIV_0; MULT_CLAUSES; DIV_ZERO]),5,7;
    ~((n:num) = 0)
    ==> (m:num) DIV (n:num) DIV (p:num) =
        (m:num) DIV ((n:num) * (p:num)) [8]
    proof
      assume ~((n:num) = 0) [9];
      !(k:num).
          ((k:num) <= (m:num) DIV (n:num) DIV (p:num)) =
          ((k:num) <= (m:num) DIV ((n:num) * (p:num))) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE_RDIV_EQ; MULT_EQ_0; MULT_ASSOC]),5,9;
      (m:num) DIV (n:num) DIV (p:num) = (m:num) DIV ((n:num) * (p:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_ANTISYM] (parse_term "(!k. k <= m <=> k <= n) ==> m = n"))),5,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIV_0; MULT_CLAUSES; DIV_ZERO]),5,9,11;
    (m:num) DIV (n:num) DIV (p:num) = (m:num) DIV ((n:num) * (p:num)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; DIV_ZERO]),5,12;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,4;
|miz}));;

let DIV_MOD = Miz3_inline.prove
 (`!m n p. (m DIV n) MOD p = (m MOD (n * p)) DIV n`,
  ("@binding:arith.ml:1591:4:DIV_MOD:0", {miz|!(m:num) (n:num) (p:num).
    ((m:num) DIV (n:num)) MOD (p:num) =
    ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [1]
proof
  !(m:num) (p:num) (n:num).
      ((m:num) DIV (n:num)) MOD (p:num) =
      ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [2]
  proof
    let m p n be num;
    (p:num) = 0
    ==> ((m:num) DIV (n:num)) MOD (p:num) =
        ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [3]
    proof
      assume (p:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),4;
    ~((p:num) = 0)
    ==> ((m:num) DIV (n:num)) MOD (p:num) =
        ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [5]
    proof
      assume ~((p:num) = 0) [6];
      (n:num) = 0
      ==> ((m:num) DIV (n:num)) MOD (p:num) =
          ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [7]
      proof
        assume (n:num) = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MOD_0; MULT_CLAUSES; DIV_ZERO]),6,8;
      ~((n:num) = 0)
      ==> ((m:num) DIV (n:num)) MOD (p:num) =
          ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [9]
      proof
        assume ~((n:num) = 0) [10];
        !(k:num).
            ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
            ((k:num) <= ((m:num) MOD ((n:num) * (p:num))) DIV (n:num)) [11]
        proof
          let k be num;
          (m:num) DIV (n:num) =
          (p:num) * (m:num) DIV (n:num) DIV (p:num) +
          ((m:num) DIV (n:num)) MOD (p:num) /\
          ((m:num) DIV (n:num)) MOD (p:num) < (p:num)
          ==> ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
              ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
               (m:num) DIV (n:num)) [12]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [ADD_SYM; MULT_SYM; LE_ADD_RCANCEL]),6,10;
          (m:num) DIV (n:num) =
          (m:num) DIV (n:num) DIV (p:num) * (p:num) +
          ((m:num) DIV (n:num)) MOD (p:num) /\
          ((m:num) DIV (n:num)) MOD (p:num) < (p:num)
          ==> ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
              ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
               (m:num) DIV (n:num)) [13]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_AC]),6,10,12;
          (~((p:num) = 0)
           ==> (m:num) DIV (n:num) =
               (m:num) DIV (n:num) DIV (p:num) * (p:num) +
               ((m:num) DIV (n:num)) MOD (p:num) /\
               ((m:num) DIV (n:num)) MOD (p:num) < (p:num))
          ==> ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
              ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
               (m:num) DIV (n:num)) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,10,13;
          ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
          ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
           (m:num) DIV (n:num)) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "m DIV n"; parse_term "p:num"] DIVISION)),6,10,14;
          (m:num) =
          (n:num) * (p:num) * (m:num) DIV ((n:num) * (p:num)) +
          (m:num) MOD ((n:num) * (p:num)) /\
          (m:num) MOD ((n:num) * (p:num)) < (n:num) * (p:num)
          ==> ((k:num) * (n:num) +
               (n:num) * (p:num) * (m:num) DIV ((n:num) * (p:num)) <=
               (m:num)) =
              ((k:num) * (n:num) <= (m:num) MOD ((n:num) * (p:num))) [16]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [ADD_SYM; MULT_SYM; LE_ADD_RCANCEL]),6,10;
          (m:num) =
          (m:num) DIV ((n:num) * (p:num)) * (n:num) * (p:num) +
          (m:num) MOD ((n:num) * (p:num)) /\
          (m:num) MOD ((n:num) * (p:num)) < (n:num) * (p:num)
          ==> ((n:num) * (k:num) +
               (n:num) * (p:num) * (m:num) DIV ((n:num) * (p:num)) <=
               (m:num)) =
              ((n:num) * (k:num) <= (m:num) MOD ((n:num) * (p:num))) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MULT_AC]),6,10,16;
          (~((n:num) * (p:num) = 0)
           ==> (m:num) =
               (m:num) DIV ((n:num) * (p:num)) * (n:num) * (p:num) +
               (m:num) MOD ((n:num) * (p:num)) /\
               (m:num) MOD ((n:num) * (p:num)) < (n:num) * (p:num))
          ==> ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
               (m:num) DIV (n:num)) =
              ((k:num) <=
               ((m:num) MOD ((n:num) * (p:num))) DIV (n:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LE_RDIV_EQ; MULT_EQ_0; DIV_DIV; LEFT_ADD_DISTRIB]),6,10,17;
          ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
           (m:num) DIV (n:num)) =
          ((k:num) <= ((m:num) MOD ((n:num) * (p:num))) DIV (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "m:num"; parse_term "n * p:num"] DIVISION)),6,10,18;
          ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) =
          ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
           (m:num) DIV (n:num)) /\
          ((k:num) + (p:num) * (m:num) DIV (n:num) DIV (p:num) <=
           (m:num) DIV (n:num)) =
          ((k:num) <= ((m:num) MOD ((n:num) * (p:num))) DIV (n:num)) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),6,10,15,19;
          ?(y:bool).
              ((k:num) <= ((m:num) DIV (n:num)) MOD (p:num)) = (y:bool) /\
              (y:bool) =
              ((k:num) <=
               ((m:num) MOD ((n:num) * (p:num))) DIV (n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "k + p * ((m DIV n) DIV p) <= (m DIV n)")),6,10,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,10,21;
        ((m:num) DIV (n:num)) MOD (p:num) =
        ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_ANTISYM] (parse_term "(!k. k <= m <=> k <= n) ==> m = n"))),6,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOD_0; MULT_CLAUSES; DIV_ZERO]),6,10,22;
      ((m:num) DIV (n:num)) MOD (p:num) =
      ((m:num) MOD ((n:num) * (p:num))) DIV (n:num) [23]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 0")),6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES]),6,23;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_MULT_MOD = Miz3_inline.prove
 (`!m n p. m MOD (n * p) = n * (m DIV n) MOD p + m MOD n`,
  ("@binding:arith.ml:1605:4:MOD_MULT_MOD:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) MOD ((n:num) * (p:num)) =
    (n:num) * ((m:num) DIV (n:num)) MOD (p:num) + (m:num) MOD (n:num) [1]
proof
  !(p:num) (m:num) (n:num).
      (m:num) MOD ((n:num) * (p:num)) =
      (n:num) * ((m:num) DIV (n:num)) MOD (p:num) + (m:num) MOD (n:num) [2]
  proof
    let p m n be num;
    (n:num) = 0
    ==> (m:num) MOD ((n:num) * (p:num)) =
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO; ADD_CLAUSES]),4;
    ~((n:num) = 0)
    ==> (m:num) MOD ((n:num) * (p:num)) =
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [5]
    proof
      assume ~((n:num) = 0) [6];
      (p:num) = 0
      ==> (m:num) MOD ((n:num) * (p:num)) =
          (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
          (m:num) MOD (n:num) [7]
      proof
        assume (p:num) = 0 [8];
        (m:num) = (n:num) * (m:num) DIV (n:num) + (m:num) MOD (n:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_METIS_TAC [DIVISION; MULT_SYM]),6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO]),6,8,9;
      ~((p:num) = 0)
      ==> (m:num) MOD ((n:num) * (p:num)) =
          (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
          (m:num) MOD (n:num) [10]
      proof
        assume ~((p:num) = 0) [11];
        (m:num) =
        (n:num) *
        ((m:num) DIV (n:num) DIV (p:num) * (p:num) +
         ((m:num) DIV (n:num)) MOD (p:num)) +
        (m:num) MOD (n:num) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [DIVISION_SIMP]),6,11;
        (m:num) =
        (n:num) * (m:num) DIV ((n:num) * (p:num)) * (p:num) +
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; ADD_ASSOC; GSYM DIV_DIV]),6,11,12;
        (m:num) =
        (m:num) DIV ((n:num) * (p:num)) * (n:num) * (p:num) +
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [AC MULT_AC (parse_term "d * n * p = n * (d * p)")]),6,11,13;
        (m:num) DIV (n:num) DIV (p:num) * (n:num) * (p:num) +
        (m:num) MOD ((n:num) * (p:num)) =
        (m:num) DIV (n:num) DIV (p:num) * (n:num) * (p:num) +
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIVISION_SIMP; DIV_DIV]),6,11,14;
        ?(a:num).
            (a:num) + (m:num) MOD ((n:num) * (p:num)) =
            (a:num) +
            (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
            (m:num) MOD (n:num) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m DIV n DIV p * n * p")),6,11,15;
        (m:num) MOD ((n:num) * (p:num)) =
        (n:num) * ((m:num) DIV (n:num)) MOD (p:num) +
        (m:num) MOD (n:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [EQ_ADD_LCANCEL] (parse_term "(?a. a + x = a + y) ==> x = y"))),6,11,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),6,11,17;
      (m:num) MOD ((n:num) * (p:num)) =
      (n:num) * ((m:num) DIV (n:num)) MOD (p:num) + (m:num) MOD (n:num) [18]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),6,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO; ADD_CLAUSES]),6,18;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let MOD_MOD_EXP_MIN = Miz3_inline.prove
 (`!x p m n. x MOD (p EXP m) MOD (p EXP n) = x MOD (p EXP (MIN m n))`,
  ("@binding:arith.ml:1620:4:MOD_MOD_EXP_MIN:0", {miz|!(x:num) (p:num) (m:num) (n:num).
    (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
    (x:num) MOD (p:num) EXP (MIN:num->num->num) (m:num) (n:num) [1]
proof
  let x p m n be num;
  (p:num) = 0
  ==> (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
      (x:num) MOD (p:num) EXP (MIN:num->num->num) (m:num) (n:num) [2]
  proof
    assume (p:num) = 0 [3];
    (m:num) = 0
    ==> (x:num) MOD
        (if (m:num) = 0 then 1 else 0) MOD
        (if (n:num) = 0 then 1 else 0) =
        (x:num) MOD
        (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
         then 1
         else 0) [4]
    proof
      assume (m:num) = 0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MOD_ZERO; MOD_1; MOD_0; LE_0]),3,5;
    ~((m:num) = 0)
    ==> (x:num) MOD
        (if (m:num) = 0 then 1 else 0) MOD
        (if (n:num) = 0 then 1 else 0) =
        (x:num) MOD
        (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
         then 1
         else 0) [6]
    proof
      assume ~((m:num) = 0) [7];
      (m:num) <= (n:num)
      ==> (x:num) MOD (if (n:num) = 0 then 1 else 0) =
          (x:num) MOD
          (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
           then 1
           else 0) [8]
      proof
        assume (m:num) <= (n:num) [9];
        (n:num) = 0 ==> (x:num) MOD 1 = (x:num) MOD 0 [10]
        proof
          assume (n:num) = 0 [11];
          (x:num) MOD 1 = (x:num) MOD 0 [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE]),3,7,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,11,12;
        ~((n:num) = 0) ==> (x:num) MOD 0 = (x:num) MOD 0 [13]
        proof
          assume ~((n:num) = 0) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,9,14;
        (x:num) MOD (if (n:num) = 0 then 1 else 0) = (x:num) MOD 0 [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),3,7,9,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,15;
      ~((m:num) <= (n:num))
      ==> (x:num) MOD (if (n:num) = 0 then 1 else 0) =
          (x:num) MOD
          (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
           then 1
           else 0) [16]
      proof
        assume ~((m:num) <= (n:num)) [17];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),3,7,17;
      (x:num) MOD (if (n:num) = 0 then 1 else 0) =
      (x:num) MOD
      (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
       then 1
       else 0) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m:num <= n")),3,7,8,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MOD_ZERO; MOD_1; MOD_0; LE_0]),3,7,18;
    (x:num) MOD
    (if (m:num) = 0 then 1 else 0) MOD
    (if (n:num) = 0 then 1 else 0) =
    (x:num) MOD
    (if (if (m:num) <= (n:num) then (m:num) else (n:num)) = 0
     then 1
     else 0) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP_ZERO; MIN]),3,19;
  ~((p:num) = 0)
  ==> (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
      (x:num) MOD (p:num) EXP (MIN:num->num->num) (m:num) (n:num) [20]
  proof
    assume ~((p:num) = 0) [21];
    (m:num) <= (n:num)
    ==> (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
        (x:num) MOD
        (p:num) EXP (if (m:num) <= (n:num) then (m:num) else (n:num)) [22]
    proof
      assume (m:num) <= (n:num) [23];
      !(d:num).
          (x:num) MOD
          (p:num) EXP (m:num) MOD
          (p:num) EXP ((m:num) + (d:num)) =
          (x:num) MOD (p:num) EXP (m:num) [24]
      proof
        let d be num;
        (x:num) MOD (p:num) EXP (m:num) < (p:num) EXP (m:num) /\
        (p:num) EXP (m:num) <= (p:num) EXP ((m:num) + (d:num)) [25]
          by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIVISION; EXP_EQ_0; LE_EXP; LE_ADD]),21;
        ?(n:num).
            (x:num) MOD (p:num) EXP (m:num) < (n:num) /\
            (n:num) <= (p:num) EXP ((m:num) + (d:num)) [26]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p EXP m")),21,25;
        (x:num) MOD (p:num) EXP (m:num) <
        (p:num) EXP ((m:num) + (d:num)) [27]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC LTE_TRANS),21,26;
      qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MOD_LT),21,27;
      (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
      (x:num) MOD (p:num) EXP (m:num) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS]))),21,23,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),21,23,28;
    ~((m:num) <= (n:num))
    ==> (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
        (x:num) MOD
        (p:num) EXP (if (m:num) <= (n:num) then (m:num) else (n:num)) [29]
    proof
      assume ~((m:num) <= (n:num)) [30];
      ?(d:num). (m:num) = (n:num) + (d:num) [31]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_CASES; LE_EXISTS]),21,30;
      !(d:num).
          (x:num) MOD
          (p:num) EXP ((n:num) + (d:num)) MOD
          (p:num) EXP (n:num) =
          (x:num) MOD (p:num) EXP (n:num) [32]
      proof
        let d be num;
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [EXP_ADD; MOD_MOD; MULT_EQ_0; EXP_EQ_0]),21,30;
      (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
      (x:num) MOD (p:num) EXP (n:num) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?d. m = n + d") (CHOOSE_THEN SUBST1_TAC)),21,30,31,32;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),21,30,33;
    (x:num) MOD (p:num) EXP (m:num) MOD (p:num) EXP (n:num) =
    (x:num) MOD
    (p:num) EXP (if (m:num) <= (n:num) then (m:num) else (n:num)) [34]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m:num <= n")),21,22,29;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MIN]),21,34;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "p = 0")),2,20;
|miz}));;

let DIV_EXP,MOD_EXP = ((Miz3_inline.theorem "@binding:arith.ml:1637:4:DIV_EXP:0" {miz|!(m:num) (n:num) (p:num).
    ~((m:num) = 0)
    ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
        (if (p:num) <= (n:num)
         then (m:num) EXP ((n:num) - (p:num))
         else if (m:num) = 1 then 1 else 0) [1]
proof
  !(p:num) (m:num) (n:num).
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [2]
  proof
    let p m n be num;
    (m:num) = 0
    ==> (~((m:num) = 0)
         ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
             (if (p:num) <= (n:num)
              then (m:num) EXP ((n:num) - (p:num))
              else if (m:num) = 1 then 1 else 0)) /\
        (~((m:num) = 0)
         ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
             (if (p:num) <= (n:num) \/ (m:num) = 1
              then 0
              else (m:num) EXP (n:num))) [3]
    proof
      assume (m:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((m:num) = 0)
    ==> (~((m:num) = 0)
         ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
             (if (p:num) <= (n:num)
              then (m:num) EXP ((n:num) - (p:num))
              else if (m:num) = 1 then 1 else 0)) /\
        (~((m:num) = 0)
         ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
             (if (p:num) <= (n:num) \/ (m:num) = 1
              then 0
              else (m:num) EXP (n:num))) [5]
    proof
      assume ~((m:num) = 0) [6];
      (p:num) <= (n:num)
      ==> (m:num) EXP (n:num) =
          (if (p:num) <= (n:num)
           then (m:num) EXP ((n:num) - (p:num))
           else if (m:num) = 1 then 1 else 0) *
          (m:num) EXP (p:num) +
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) /\
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) <
          (m:num) EXP (p:num) [7]
      proof
        assume (p:num) <= (n:num) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM EXP_ADD; EXP_LT_0; SUB_ADD; ADD_CLAUSES]),6,8;
      ~((p:num) <= (n:num))
      ==> (m:num) EXP (n:num) =
          (if (p:num) <= (n:num)
           then (m:num) EXP ((n:num) - (p:num))
           else if (m:num) = 1 then 1 else 0) *
          (m:num) EXP (p:num) +
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) /\
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) <
          (m:num) EXP (p:num) [9]
      proof
        assume ~((p:num) <= (n:num)) [10];
        (m:num) = 1
        ==> (m:num) EXP (n:num) =
            (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
            (m:num) EXP (p:num) [11]
        proof
          assume (m:num) = 1 [12];
          0 < 1 [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LT; GSYM NOT_LT; ONE; TWO]),6,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; ADD_CLAUSES; MULT_CLAUSES; LT_EXP]),6,10,12,13;
        ~((m:num) = 1)
        ==> (m:num) EXP (n:num) =
            (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
            (m:num) EXP (p:num) [14]
        proof
          assume ~((m:num) = 1) [15];
          ~((m:num) = (SUC:num->num) 0 \/ (m:num) = 0) /\
          (n:num) < (p:num) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [SYM ONE; GSYM NOT_LE]),6,10,15;
          2 <= (m:num) /\ (n:num) < (p:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT; GSYM NOT_LT; ONE; TWO]),6,10,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; ADD_CLAUSES; MULT_CLAUSES; LT_EXP]),6,10,15,17;
        (m:num) EXP (n:num) =
        (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
        (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
        (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
        (m:num) EXP (p:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,10,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM EXP_ADD; EXP_LT_0; SUB_ADD; ADD_CLAUSES]),6,10,18;
      (m:num) EXP (n:num) =
      (if (p:num) <= (n:num)
       then (m:num) EXP ((n:num) - (p:num))
       else if (m:num) = 1 then 1 else 0) *
      (m:num) EXP (p:num) +
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) /\
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) <
      (m:num) EXP (p:num) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p:num <= n")),6,7,9;
      (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
      (if (p:num) <= (n:num)
       then (m:num) EXP ((n:num) - (p:num))
       else if (m:num) = 1 then 1 else 0) /\
      (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,20;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  !(m:num) (n:num) (p:num).
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:num) (n:num) (p:num).
       ~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
  (!(m:num) (n:num) (p:num).
       ~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),21;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. ~(m = 0)\n            ==> (m EXP n) DIV (m EXP p) =\n                if p <= n then m EXP (n - p)\n                else if m = 1 then 1 else 0) /\\\n   (!m n p. ~(m = 0)\n            ==> (m EXP n) MOD (m EXP p) =\n                if p <= n \\/ m = 1 then 0 else m EXP n)") (ACCEPT_TAC o CONJUNCT1)),22;
|miz}),(Miz3_inline.theorem "@binding:arith.ml:1637:12:MOD_EXP:0" {miz|!(m:num) (n:num) (p:num).
    ~((m:num) = 0)
    ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
        (if (p:num) <= (n:num) \/ (m:num) = 1
         then 0
         else (m:num) EXP (n:num)) [1]
proof
  !(p:num) (m:num) (n:num).
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [2]
  proof
    let p m n be num;
    (m:num) = 0
    ==> (~((m:num) = 0)
         ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
             (if (p:num) <= (n:num)
              then (m:num) EXP ((n:num) - (p:num))
              else if (m:num) = 1 then 1 else 0)) /\
        (~((m:num) = 0)
         ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
             (if (p:num) <= (n:num) \/ (m:num) = 1
              then 0
              else (m:num) EXP (n:num))) [3]
    proof
      assume (m:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((m:num) = 0)
    ==> (~((m:num) = 0)
         ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
             (if (p:num) <= (n:num)
              then (m:num) EXP ((n:num) - (p:num))
              else if (m:num) = 1 then 1 else 0)) /\
        (~((m:num) = 0)
         ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
             (if (p:num) <= (n:num) \/ (m:num) = 1
              then 0
              else (m:num) EXP (n:num))) [5]
    proof
      assume ~((m:num) = 0) [6];
      (p:num) <= (n:num)
      ==> (m:num) EXP (n:num) =
          (if (p:num) <= (n:num)
           then (m:num) EXP ((n:num) - (p:num))
           else if (m:num) = 1 then 1 else 0) *
          (m:num) EXP (p:num) +
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) /\
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) <
          (m:num) EXP (p:num) [7]
      proof
        assume (p:num) <= (n:num) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM EXP_ADD; EXP_LT_0; SUB_ADD; ADD_CLAUSES]),6,8;
      ~((p:num) <= (n:num))
      ==> (m:num) EXP (n:num) =
          (if (p:num) <= (n:num)
           then (m:num) EXP ((n:num) - (p:num))
           else if (m:num) = 1 then 1 else 0) *
          (m:num) EXP (p:num) +
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) /\
          (if (p:num) <= (n:num) \/ (m:num) = 1
           then 0
           else (m:num) EXP (n:num)) <
          (m:num) EXP (p:num) [9]
      proof
        assume ~((p:num) <= (n:num)) [10];
        (m:num) = 1
        ==> (m:num) EXP (n:num) =
            (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
            (m:num) EXP (p:num) [11]
        proof
          assume (m:num) = 1 [12];
          0 < 1 [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LT; GSYM NOT_LT; ONE; TWO]),6,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; ADD_CLAUSES; MULT_CLAUSES; LT_EXP]),6,10,12,13;
        ~((m:num) = 1)
        ==> (m:num) EXP (n:num) =
            (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
            (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
            (m:num) EXP (p:num) [14]
        proof
          assume ~((m:num) = 1) [15];
          ~((m:num) = (SUC:num->num) 0 \/ (m:num) = 0) /\
          (n:num) < (p:num) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [SYM ONE; GSYM NOT_LE]),6,10,15;
          2 <= (m:num) /\ (n:num) < (p:num) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT; GSYM NOT_LT; ONE; TWO]),6,10,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ONE; ADD_CLAUSES; MULT_CLAUSES; LT_EXP]),6,10,15,17;
        (m:num) EXP (n:num) =
        (if (m:num) = 1 then 1 else 0) * (m:num) EXP (p:num) +
        (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) /\
        (if (m:num) = 1 then 0 else (m:num) EXP (n:num)) <
        (m:num) EXP (p:num) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),6,10,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM EXP_ADD; EXP_LT_0; SUB_ADD; ADD_CLAUSES]),6,10,18;
      (m:num) EXP (n:num) =
      (if (p:num) <= (n:num)
       then (m:num) EXP ((n:num) - (p:num))
       else if (m:num) = 1 then 1 else 0) *
      (m:num) EXP (p:num) +
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) /\
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) <
      (m:num) EXP (p:num) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p:num <= n")),6,7,9;
      (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
      (if (p:num) <= (n:num)
       then (m:num) EXP ((n:num) - (p:num))
       else if (m:num) = 1 then 1 else 0) /\
      (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
      (if (p:num) <= (n:num) \/ (m:num) = 1
       then 0
       else (m:num) EXP (n:num)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIVMOD_UNIQ),6,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,20;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,5;
  !(m:num) (n:num) (p:num).
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
      (~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (!(m:num) (n:num) (p:num).
       ~((m:num) = 0)
       ==> (m:num) EXP (n:num) DIV (m:num) EXP (p:num) =
           (if (p:num) <= (n:num)
            then (m:num) EXP ((n:num) - (p:num))
            else if (m:num) = 1 then 1 else 0)) /\
  (!(m:num) (n:num) (p:num).
       ~((m:num) = 0)
       ==> (m:num) EXP (n:num) MOD (m:num) EXP (p:num) =
           (if (p:num) <= (n:num) \/ (m:num) = 1
            then 0
            else (m:num) EXP (n:num))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),21;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!m n p. ~(m = 0)\n            ==> (m EXP n) DIV (m EXP p) =\n                if p <= n then m EXP (n - p)\n                else if m = 1 then 1 else 0) /\\\n   (!m n p. ~(m = 0)\n            ==> (m EXP n) MOD (m EXP p) =\n                if p <= n \\/ m = 1 then 0 else m EXP n)") (ACCEPT_TAC o CONJUNCT2)),22;
|miz}));;

let FORALL_LT_MOD_THM = Miz3_inline.prove
 (`!P n. (!a. a < n ==> P a) <=> n = 0 \/ !a. P(a MOD n)`,
  ("@binding:arith.ml:1655:4:FORALL_LT_MOD_THM:0", {miz|!(P:num->bool) (n:num).
    (!(a:num). (a:num) < (n:num) ==> (P:num->bool) (a:num)) =
    ((n:num) = 0 \/ (!(a:num). (P:num->bool) ((a:num) MOD (n:num)))) [1] by MESON_TAC [LT; MOD_EQ_SELF; MOD_LT_EQ];
|miz}));;

let FORALL_MOD_THM = Miz3_inline.prove
 (`!P n. ~(n = 0) ==> ((!a. P(a MOD n)) <=> (!a. a < n ==> P a))`,
  ("@binding:arith.ml:1659:4:FORALL_MOD_THM:0", {miz|!(P:num->bool) (n:num).
    ~((n:num) = 0)
    ==> (!(a:num). (P:num->bool) ((a:num) MOD (n:num))) =
        (!(a:num). (a:num) < (n:num) ==> (P:num->bool) (a:num)) [1] by SIMP_TAC [FORALL_LT_MOD_THM];
|miz}));;

let EXISTS_LT_MOD_THM = Miz3_inline.prove
 (`!P n. (?a. a < n /\ P a) <=> ~(n = 0) /\ ?a. P(a MOD n)`,
  ("@binding:arith.ml:1663:4:EXISTS_LT_MOD_THM:0", {miz|!(P:num->bool) (n:num).
    (?(a:num). (a:num) < (n:num) /\ (P:num->bool) (a:num)) =
    (~((n:num) = 0) /\ (?(a:num). (P:num->bool) ((a:num) MOD (n:num)))) [1] by MESON_TAC [LT; MOD_EQ_SELF; MOD_LT_EQ];
|miz}));;

let EXISTS_MOD_THM = Miz3_inline.prove
 (`!P n. ~(n = 0) ==> ((?a. P(a MOD n)) <=> (?a. a < n /\ P a))`,
  ("@binding:arith.ml:1667:4:EXISTS_MOD_THM:0", {miz|!(P:num->bool) (n:num).
    ~((n:num) = 0)
    ==> (?(a:num). (P:num->bool) ((a:num) MOD (n:num))) =
        (?(a:num). (a:num) < (n:num) /\ (P:num->bool) (a:num)) [1] by SIMP_TAC [EXISTS_LT_MOD_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Theorems for eliminating cutoff subtraction, predecessor, DIV and MOD.    *)
(* We have versions that introduce universal or existential quantifiers.     *)
(* ------------------------------------------------------------------------- *)

let PRE_ELIM_THM = Miz3_inline.prove
 (`P(PRE n) <=> !m. n = SUC m \/ m = 0 /\ n = 0 ==> P m`,
  ("@binding:arith.ml:1676:4:PRE_ELIM_THM:0", {miz|parameter n be num;
parameter P be num->bool;
(P:num->bool) ((PRE:num->num) (n:num)) =
(!(m:num).
     (n:num) = (SUC:num->num) (m:num) \/ (m:num) = 0 /\ (n:num) = 0
     ==> (P:num->bool) (m:num)) [1]
proof
  (P:num->bool) 0 = (!(m:num). (m:num) = 0 ==> (P:num->bool) (m:num)) [2]
    by MESON_TAC [];
  (P:num->bool) ((PRE:num->num) 0) =
  (!(m:num).
       0 = (SUC:num->num) (m:num) \/ (m:num) = 0 /\ 0 = 0
       ==> (P:num->bool) (m:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_SUC; SUC_INJ; PRE]),2;
  !(n:num).
      (P:num->bool) ((PRE:num->num) (n:num)) =
      (!(m:num).
           (n:num) = (SUC:num->num) (m:num) \/
           (m:num) = 0 /\ (n:num) = 0
           ==> (P:num->bool) (m:num))
      ==> (P:num->bool) ((PRE:num->num) ((SUC:num->num) (n:num))) =
          (!(m:num).
               (SUC:num->num) (n:num) = (SUC:num->num) (m:num) \/
               (m:num) = 0 /\ (SUC:num->num) (n:num) = 0
               ==> (P:num->bool) (m:num)) [4]
  proof
    let n be num;
    assume (P:num->bool) ((PRE:num->num) (n:num)) =
           (!(m:num).
                (n:num) = (SUC:num->num) (m:num) \/
                (m:num) = 0 /\ (n:num) = 0
                ==> (P:num->bool) (m:num)) [5];
    (P:num->bool) (n:num) =
    (!(m:num). (n:num) = (m:num) ==> (P:num->bool) (m:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; SUC_INJ; PRE]),5,6;
  !(n:num).
      (P:num->bool) ((PRE:num->num) (n:num)) =
      (!(m:num).
           (n:num) = (SUC:num->num) (m:num) \/
           (m:num) = 0 /\ (n:num) = 0
           ==> (P:num->bool) (m:num)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),7;
|miz}));;

let PRE_ELIM_THM' = Miz3_inline.prove
 (`P(PRE n) <=> ?m. (n = SUC m \/ m = 0 /\ n = 0) /\ P m`,
  ("@binding:arith.ml:1681:4:PRE_ELIM_THM':0", {miz|parameter n be num;
parameter P be num->bool;
(P:num->bool) ((PRE:num->num) (n:num)) =
(?(m:num).
     ((n:num) = (SUC:num->num) (m:num) \/ (m:num) = 0 /\ (n:num) = 0) /\
     (P:num->bool) (m:num)) [1]
proof
  (\(x:num). ~(P:num->bool) (x:num)) ((PRE:num->num) (n:num)) =
  (!(m:num).
       (n:num) = (SUC:num->num) (m:num) \/ (m:num) = 0 /\ (n:num) = 0
       ==> (\(x:num). ~(P:num->bool) (x:num)) (m:num))
  ==> (P:num->bool) ((PRE:num->num) (n:num)) =
      (?(m:num).
           ((n:num) = (SUC:num->num) (m:num) \/
            (m:num) = 0 /\ (n:num) = 0) /\
           (P:num->bool) (m:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (INST [((parse_term "\\x:num. ~P x"), (parse_term "P:num->bool"))]
     PRE_ELIM_THM)),2;
|miz}));;

let SUB_ELIM_THM = Miz3_inline.prove
 (`P(a - b) <=> !d. a = b + d \/ a < b /\ d = 0 ==> P d`,
  ("@binding:arith.ml:1685:4:SUB_ELIM_THM:0", {miz|parameter a b be num;
parameter P be num->bool;
(P:num->bool) ((a:num) - (b:num)) =
(!(d:num).
     (a:num) = (b:num) + (d:num) \/ (a:num) < (b:num) /\ (d:num) = 0
     ==> (P:num->bool) (d:num)) [1]
proof
  (a:num) < (b:num)
  ==> (P:num->bool) ((a:num) - (b:num)) =
      (!(d:num).
           (a:num) = (b:num) + (d:num) \/
           (a:num) < (b:num) /\ (d:num) = 0
           ==> (P:num->bool) (d:num)) [2]
  proof
    assume (a:num) < (b:num) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NOT_LT; SUB_EQ_0; LT_IMP_LE; LE_ADD]),3;
  (b:num) <= (a:num)
  ==> (P:num->bool) ((a:num) - (b:num)) =
      (!(d:num).
           (a:num) = (b:num) + (d:num) \/
           (a:num) < (b:num) /\ (d:num) = 0
           ==> (P:num->bool) (d:num)) [4]
  proof
    assume (b:num) <= (a:num) [5];
    !(e:num).
        (P:num->bool) (((b:num) + (e:num)) - (b:num)) =
        (!(d:num).
             (b:num) + (e:num) = (b:num) + (d:num) \/
             (b:num) + (e:num) < (b:num) /\ (d:num) = 0
             ==> (P:num->bool) (d:num)) [6]
    proof
      let e be num;
      (P:num->bool) (e:num) =
      (!(d:num). (e:num) = (d:num) ==> (P:num->bool) (d:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ADD_SUB2; GSYM NOT_LE; LE_ADD; EQ_ADD_LCANCEL]),5,7;
    (P:num->bool) ((a:num) - (b:num)) =
    (!(d:num).
         (a:num) = (b:num) + (d:num) \/
         (a:num) < (b:num) /\ (d:num) = 0
         ==> (P:num->bool) (d:num)) [8] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "e:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,8;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] LTE_CASES)),2,4;
|miz}));;

let SUB_ELIM_THM' = Miz3_inline.prove
 (`P(a - b) <=> ?d. (a = b + d \/ a < b /\ d = 0) /\ P d`,
  ("@binding:arith.ml:1692:4:SUB_ELIM_THM':0", {miz|parameter a b be num;
parameter P be num->bool;
(P:num->bool) ((a:num) - (b:num)) =
(?(d:num).
     ((a:num) = (b:num) + (d:num) \/ (a:num) < (b:num) /\ (d:num) = 0) /\
     (P:num->bool) (d:num)) [1]
proof
  (\(x:num). ~(P:num->bool) (x:num)) ((a:num) - (b:num)) =
  (!(d:num).
       (a:num) = (b:num) + (d:num) \/ (a:num) < (b:num) /\ (d:num) = 0
       ==> (\(x:num). ~(P:num->bool) (x:num)) (d:num))
  ==> (P:num->bool) ((a:num) - (b:num)) =
      (?(d:num).
           ((a:num) = (b:num) + (d:num) \/
            (a:num) < (b:num) /\ (d:num) = 0) /\
           (P:num->bool) (d:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (INST [((parse_term "\\x:num. ~P x"), (parse_term "P:num->bool"))]
     SUB_ELIM_THM)),2;
|miz}));;

let DIVMOD_ELIM_THM = Miz3_inline.prove
 (`P (m DIV n) (m MOD n) <=>
        !q r. n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n ==> P q r`,
  ("@binding:arith.ml:1696:4:DIVMOD_ELIM_THM:0", {miz|parameter m n be num;
parameter P be num->num->bool;
(P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
(!(q:num) (r:num).
     (n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
     (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
     ==> (P:num->num->bool) (q:num) (r:num)) [1]
proof
  (n:num) = 0
  ==> (P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
      (!(q:num) (r:num).
           (n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
           ==> (P:num->num->bool) (q:num) (r:num)) [2]
  proof
    assume (n:num) = 0 [3];
    (P:num->num->bool) ((m:num) DIV 0) ((m:num) MOD 0) =
    (!(q:num) (r:num).
         (q:num) = 0 /\ (r:num) = (m:num) \/
         (m:num) = (q:num) * 0 + (r:num) /\ (r:num) < 0
         ==> (P:num->num->bool) (q:num) (r:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [DIVISION_0; LT]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((n:num) = 0)
  ==> (P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
      (!(q:num) (r:num).
           (n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
           (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
           ==> (P:num->num->bool) (q:num) (r:num)) [5]
  proof
    assume ~((n:num) = 0) [6];
    (!(m':num).
         (m':num) =
         (m':num) DIV (n:num) * (n:num) + (m':num) MOD (n:num) /\
         (m':num) MOD (n:num) < (n:num))
    ==> (P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
        (!(q:num) (r:num).
             (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
             ==> (P:num->num->bool) (q:num) (r:num)) [7]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [DIVMOD_UNIQ]),6;
    (P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
    (!(q:num) (r:num).
         (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
         ==> (P:num->num->bool) (q:num) (r:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION))),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,8;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,5;
|miz}));;

let DIVMOD_ELIM_THM' = Miz3_inline.prove
 (`P (m DIV n) (m MOD n) <=>
        ?q r. (n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n) /\ P q r`,
  ("@binding:arith.ml:1703:4:DIVMOD_ELIM_THM':0", {miz|parameter m n be num;
parameter P be num->num->bool;
(P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
(?(q:num) (r:num).
     ((n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
      (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) /\
     (P:num->num->bool) (q:num) (r:num)) [1]
proof
  (\(x:num) (y:num). ~(P:num->num->bool) (x:num) (y:num))
  ((m:num) DIV (n:num))
  ((m:num) MOD (n:num)) =
  (!(q:num) (r:num).
       (n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
       (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)
       ==> (\(x:num) (y:num). ~(P:num->num->bool) (x:num) (y:num))
           (q:num)
           (r:num))
  ==> (P:num->num->bool) ((m:num) DIV (n:num)) ((m:num) MOD (n:num)) =
      (?(q:num) (r:num).
           ((n:num) = 0 /\ (q:num) = 0 /\ (r:num) = (m:num) \/
            (m:num) = (q:num) * (n:num) + (r:num) /\ (r:num) < (n:num)) /\
           (P:num->num->bool) (q:num) (r:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (INST
     [((parse_term "\\x:num y:num. ~P x y"), (parse_term "P:num->num->bool"))]
     DIVMOD_ELIM_THM)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pushing and pulling to combine nested MOD terms into a single MOD.        *)
(* ------------------------------------------------------------------------- *)

let MOD_DOWN_CONV =
  let MOD_SUC_MOD = METIS[ADD1; MOD_ADD_MOD; MOD_MOD_REFL]
   `(SUC(m MOD n)) MOD n = SUC m MOD n` in
  let addmul_conv = GEN_REWRITE_CONV I
    [GSYM MOD_SUC_MOD; GSYM MOD_ADD_MOD; GSYM MOD_MULT_MOD2; GSYM MOD_EXP_MOD]
  and mod_conv = GEN_REWRITE_CONV I [MOD_MOD_REFL] in
  let rec downconv tm =
   ((addmul_conv THENC LAND_CONV downconv) ORELSEC
    (mod_conv THENC downconv) ORELSEC
    SUB_CONV downconv) tm
  and upconv =
    GEN_REWRITE_CONV DEPTH_CONV
     [MOD_SUC_MOD; MOD_ADD_MOD; MOD_MULT_MOD2; MOD_EXP_MOD; MOD_MOD_REFL] in
  downconv THENC upconv;;

(* ------------------------------------------------------------------------- *)
(* Crude but useful conversion for cancelling down equations.                *)
(* ------------------------------------------------------------------------- *)

let NUM_CANCEL_CONV =
  let rec minter i l1' l2' l1 l2 =
    if l1 = [] then (i,l1',l2'@l2)
    else if l2 = [] then (i,l1@l1',l2') else
    let h1 = hd l1 and h2 = hd l2 in
    if h1 = h2 then minter (h1::i) l1' l2' (tl l1) (tl l2)
    else if h1 < h2 then minter i (h1::l1') l2' (tl l1) l2
    else minter i l1' (h2::l2') l1 (tl l2) in
  let add_tm = `(+)` and eq_tm = `(=) :num->num->bool` in
  let EQ_ADD_LCANCEL_0' =
    GEN_REWRITE_RULE (funpow 2 BINDER_CONV o LAND_CONV) [EQ_SYM_EQ]
      EQ_ADD_LCANCEL_0 in
  let AC_RULE = AC ADD_AC in
  fun tm ->
    let l,r = dest_eq tm in
    let lats = sort (<=) (binops `(+)` l)
    and rats = sort (<=) (binops `(+)` r) in
    let i,lats',rats' = minter [] [] [] lats rats in
    let l' = list_mk_binop add_tm (i @ lats')
    and r' = list_mk_binop add_tm (i @ rats') in
    let lth = AC_RULE (mk_eq(l,l'))
    and rth = AC_RULE (mk_eq(r,r')) in
    let eth = MK_COMB(AP_TERM eq_tm lth,rth) in
    GEN_REWRITE_RULE (RAND_CONV o REPEATC)
      [EQ_ADD_LCANCEL; EQ_ADD_LCANCEL_0; EQ_ADD_LCANCEL_0'] eth;;

(* ------------------------------------------------------------------------- *)
(* This is handy for easing MATCH_MP on inequalities.                        *)
(* ------------------------------------------------------------------------- *)

let LE_IMP =
  let pth = PURE_ONCE_REWRITE_RULE[IMP_CONJ] LE_TRANS in
  fun th -> GEN_ALL(MATCH_MP pth (SPEC_ALL th));;

(* ------------------------------------------------------------------------- *)
(* Binder for "the minimal n such that".                                     *)
(* ------------------------------------------------------------------------- *)

parse_as_binder "minimal";;

let minimal = new_definition
  `(minimal) (P:num->bool) = @n. P n /\ !m. m < n ==> ~(P m)`;;

let MINIMAL = Miz3_inline.prove
 (`!P. (?n. P n) <=> P((minimal) P) /\ (!m. m < (minimal) P ==> ~(P m))`,
  ("@binding:arith.ml:1775:4:MINIMAL:0", {miz|!(P:num->bool).
    (?(n:num). (P:num->bool) (n:num)) =
    ((P:num->bool) (((minimal):(num->bool)->num) (P:num->bool)) /\
     (!(m:num).
          (m:num) < ((minimal):(num->bool)->num) (P:num->bool)
          ==> ~(P:num->bool) (m:num))) [1]
proof
  let P be num->bool;
  (?(n:num). (P:num->bool) (n:num)) =
  (?(n:num).
       (P:num->bool) (n:num) /\
       (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))) [2]
    by REWRITE_TAC [GSYM num_WOP];
  (?(n:num). (P:num->bool) (n:num)) =
  ((P:num->bool)
   (@(n:num).
        (P:num->bool) (n:num) /\
        (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))) /\
   (!(m:num).
        (m:num) <
        (@(n:num).
             (P:num->bool) (n:num) /\
             (!(m':num).
                  (m':num) < (n:num) ==> ~(P:num->bool) (m':num)))
        ==> ~(P:num->bool) (m:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (RAND_CONV SELECT_CONV)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [minimal]),3;
|miz}));;

let MINIMAL_UNIQUE = Miz3_inline.prove
 (`!P n. P n /\ (!m. m < n ==> ~P m) ==> (minimal) P = n`,
  ("@binding:arith.ml:1780:4:MINIMAL_UNIQUE:0", {miz|!(P:num->bool) (n:num).
    (P:num->bool) (n:num) /\
    (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))
    ==> ((minimal):(num->bool)->num) (P:num->bool) = (n:num) [1]
proof
  !(P:num->bool) (n:num).
      (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))
      ==> (P:num->bool) (n:num)
      ==> ((minimal):(num->bool)->num) (P:num->bool) = (n:num) [2]
  proof
    let P be num->bool;
    let n be num;
    assume !(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num) [3];
    assume (P:num->bool) (n:num) [4];
    !(y:num).
        (\(n':num).
             (P:num->bool) (n':num) /\
             (!(m:num). (m:num) < (n':num) ==> ~(P:num->bool) (m:num)))
        (y:num) =
        (y:num) =
        (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT_CASES]),4,3;
    (@(n':num).
         (P:num->bool) (n':num) /\
         (!(m:num). (m:num) < (n':num) ==> ~(P:num->bool) (m:num))) =
    (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [minimal]),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LE_MINIMAL = Miz3_inline.prove
 (`!P n.
        (?r. P r) ==> (n <= (minimal) P <=> !i. P i ==> n <= i)`,
  ("@binding:arith.ml:1785:4:LE_MINIMAL:0", {miz|!(P:num->bool) (n:num).
    (?(r:num). (P:num->bool) (r:num))
    ==> ((n:num) <= ((minimal):(num->bool)->num) (P:num->bool)) =
        (!(i:num). (P:num->bool) (i:num) ==> (n:num) <= (i:num)) [1]
proof
  let P be num->bool;
  let n be num;
  (P:num->bool) (((minimal):(num->bool)->num) (P:num->bool)) /\
  (!(m:num).
       (m:num) < ((minimal):(num->bool)->num) (P:num->bool)
       ==> ~(P:num->bool) (m:num))
  ==> ((n:num) <= ((minimal):(num->bool)->num) (P:num->bool)) =
      (!(i:num). (P:num->bool) (i:num) ==> (n:num) <= (i:num)) [2]
    by MESON_TAC [NOT_LE; LE_TRANS];
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [MINIMAL]),2;
|miz}));;

let MINIMAL_LE = Miz3_inline.prove
 (`!P n. (?r. P r) ==> ((minimal) P <= n <=> ?i. i <= n /\ P i)`,
  ("@binding:arith.ml:1791:4:MINIMAL_LE:0", {miz|!(P:num->bool) (n:num).
    (?(r:num). (P:num->bool) (r:num))
    ==> (((minimal):(num->bool)->num) (P:num->bool) <= (n:num)) =
        (?(i:num). (i:num) <= (n:num) /\ (P:num->bool) (i:num)) [1]
proof
  !(P:num->bool) (n:num).
      (?(r:num). (P:num->bool) (r:num))
      ==> ~(!(i:num).
                (P:num->bool) (i:num)
                ==> (SUC:num->num) (n:num) <= (i:num)) =
          (?(i:num).
               ~((SUC:num->num) (n:num) <= (i:num)) /\
               (P:num->bool) (i:num)) [2] by MESON_TAC [];
  !(P:num->bool) (n:num).
      (?(r:num). (P:num->bool) (r:num))
      ==> ~((SUC:num->num) (n:num) <=
            ((minimal):(num->bool)->num) (P:num->bool)) =
          (?(i:num).
               ~((SUC:num->num) (n:num) <= (i:num)) /\
               (P:num->bool) (i:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_MINIMAL]),2;
  !(P:num->bool) (n:num).
      (?(r:num). (P:num->bool) (r:num))
      ==> ~((n:num) < ((minimal):(num->bool)->num) (P:num->bool)) =
          (?(i:num). ~((n:num) < (i:num)) /\ (P:num->bool) (i:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM LE_SUC_LT]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM NOT_LT]),4;
|miz}));;

let MINIMAL_UBOUND = Miz3_inline.prove
 (`!P n. P n ==> (minimal) P <= n`,
  ("@binding:arith.ml:1796:4:MINIMAL_UBOUND:0", {miz|!(P:num->bool) (n:num).
    (P:num->bool) (n:num)
    ==> ((minimal):(num->bool)->num) (P:num->bool) <= (n:num) [1] by MESON_TAC [MINIMAL; NOT_LT];
|miz}));;

let MINIMAL_LBOUND = Miz3_inline.prove
 (`!P n. (?r. P r) /\ (!m. m < n ==> ~P m) ==> n <= (minimal) P`,
  ("@binding:arith.ml:1800:4:MINIMAL_LBOUND:0", {miz|!(P:num->bool) (n:num).
    (?(r:num). (P:num->bool) (r:num)) /\
    (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))
    ==> (n:num) <= ((minimal):(num->bool)->num) (P:num->bool) [1]
proof
  !(P:num->bool) (n:num).
      (?(r:num). (P:num->bool) (r:num)) /\
      (!(m:num). (m:num) < (n:num) ==> ~(P:num->bool) (m:num))
      ==> (!(i:num). (P:num->bool) (i:num) ==> (n:num) <= (i:num)) [2]
    by MESON_TAC [NOT_LT];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_MINIMAL]),2;
|miz}));;

let MINIMAL_MONO = Miz3_inline.prove
 (`!P Q. (?n. P n) /\ (!n. P n ==> Q n) ==> (minimal) Q <= (minimal) P`,
  ("@binding:arith.ml:1804:4:MINIMAL_MONO:0", {miz|!(P:num->bool) (Q:num->bool).
    (?(n:num). (P:num->bool) (n:num)) /\
    (!(n:num). (P:num->bool) (n:num) ==> (Q:num->bool) (n:num))
    ==> ((minimal):(num->bool)->num) (Q:num->bool) <=
        ((minimal):(num->bool)->num) (P:num->bool) [1]
proof
  !(Q:num->bool) (P:num->bool).
      (?(n:num). (P:num->bool) (n:num)) /\
      (!(n:num). (P:num->bool) (n:num) ==> (Q:num->bool) (n:num))
      ==> ((minimal):(num->bool)->num) (Q:num->bool) <=
          ((minimal):(num->bool)->num) (P:num->bool) [2]
  proof
    let Q P be num->bool;
    (!(n:num). (P:num->bool) (n:num) ==> (Q:num->bool) (n:num))
    ==> (?(n:num). (P:num->bool) (n:num))
    ==> ((minimal):(num->bool)->num) (Q:num->bool) <=
        ((minimal):(num->bool)->num) (P:num->bool) [3]
    proof
      assume !(n:num). (P:num->bool) (n:num) ==> (Q:num->bool) (n:num) [4];
      assume ?(n:num). (P:num->bool) (n:num) [5];
      ?(n:num). (Q:num->bool) (n:num) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),5,4;
      (?(n:num). (Q:num->bool) (n:num))
      ==> ((minimal):(num->bool)->num) (Q:num->bool) <=
          ((minimal):(num->bool)->num) (P:num->bool) [7]
      proof
        assume ?(n:num). (Q:num->bool) (n:num) [8];
        !(p:num).
            (p:num) <= ((minimal):(num->bool)->num) (Q:num->bool)
            ==> (p:num) <= ((minimal):(num->bool)->num) (P:num->bool) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LE_MINIMAL]),5,4,8;
        ((minimal):(num->bool)->num) (Q:num->bool) <=
        ((minimal):(num->bool)->num) (P:num->bool) [10] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [LE_TRANS; LE_REFL]
     (parse_term "(!p:num. p <= m ==> p <= n) ==> m <= n"))),5,4,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?n:num. Q n") ASSUME_TAC),5,4,6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A common lemma for transitive relations.                                  *)
(* ------------------------------------------------------------------------- *)

let TRANSITIVE_STEPWISE_LT_EQ = Miz3_inline.prove
 (`!R. (!x y z. R x y /\ R y z ==> R x z)
         ==> ((!m n. m < n ==> R m n) <=> (!n. R n (SUC n)))`,
  ("@binding:arith.ml:1816:4:TRANSITIVE_STEPWISE_LT_EQ:0", {miz|!(R:num->num->bool).
    (!(x:num) (y:num) (z:num).
         (R:num->num->bool) (x:num) (y:num) /\
         (R:num->num->bool) (y:num) (z:num)
         ==> (R:num->num->bool) (x:num) (z:num))
    ==> (!(m:num) (n:num).
             (m:num) < (n:num) ==> (R:num->num->bool) (m:num) (n:num)) =
        (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [1]
proof
  let R be num->num->bool;
  assume !(x:num) (y:num) (z:num).
             (R:num->num->bool) (x:num) (y:num) /\
             (R:num->num->bool) (y:num) (z:num)
             ==> (R:num->num->bool) (x:num) (z:num) [2];
  (!(m:num) (n:num).
       (m:num) < (n:num) ==> (R:num->num->bool) (m:num) (n:num))
  ==> (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LT]),2;
  (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)))
  ==> (!(m:num) (n:num).
           (m:num) < (n:num) ==> (R:num->num->bool) (m:num) (n:num)) [4]
  proof
    assume !(n:num).
               (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)) [5];
    !(m:num) (n:num) (d:num).
        (n:num) = (m:num) + (SUC:num->num) (d:num)
        ==> (R:num->num->bool) (m:num)
            ((m:num) + (SUC:num->num) (d:num)) [6]
    proof
      let m be num;
      (R:num->num->bool) (m:num) ((SUC:num->num) (m:num)) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,5;
      (R:num->num->bool) (m:num) ((SUC:num->num) ((m:num) + 0)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),2,5,7;
      !(d:num).
          (R:num->num->bool) (m:num)
          ((SUC:num->num) ((m:num) + (d:num)))
          ==> (R:num->num->bool) (m:num)
              ((SUC:num->num) ((m:num) + (SUC:num->num) (d:num))) [9]
      proof
        let d be num;
        assume (R:num->num->bool) (m:num)
               ((SUC:num->num) ((m:num) + (d:num))) [10];
        (R:num->num->bool) (m:num)
        ((SUC:num->num) ((SUC:num->num) ((m:num) + (d:num)))) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),2,5,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),2,5,10,11;
      !(d:num).
          (R:num->num->bool) (m:num)
          ((SUC:num->num) ((m:num) + (d:num))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),2,5,8,9;
      !(d:num) (n:num).
          (n:num) = (m:num) + (SUC:num->num) (d:num)
          ==> (R:num->num->bool) (m:num)
              ((m:num) + (SUC:num->num) (d:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL; ADD_CLAUSES]),2,5,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2,5,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LT_EXISTS; LEFT_IMP_EXISTS_THM]),2,5,6;
qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,3,4;
|miz}));;

let TRANSITIVE_STEPWISE_LT = Miz3_inline.prove
 (`!R. (!x y z. R x y /\ R y z ==> R x z) /\ (!n. R n (SUC n))
       ==> !m n. m < n ==> R m n`,
  ("@binding:arith.ml:1825:4:TRANSITIVE_STEPWISE_LT:0", {miz|!(R:num->num->bool).
    (!(x:num) (y:num) (z:num).
         (R:num->num->bool) (x:num) (y:num) /\
         (R:num->num->bool) (y:num) (z:num)
         ==> (R:num->num->bool) (x:num) (z:num)) /\
    (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)))
    ==> (!(m:num) (n:num).
             (m:num) < (n:num) ==> (R:num->num->bool) (m:num) (n:num)) [1]
proof
  let R be num->num->bool;
  (!(x:num) (y:num) (z:num).
       (R:num->num->bool) (x:num) (y:num) /\
       (R:num->num->bool) (y:num) (z:num)
       ==> (R:num->num->bool) (x:num) (z:num))
  ==> (!(m:num) (n:num).
           (m:num) < (n:num) ==> (R:num->num->bool) (m:num) (n:num)) =
      (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [2]
    by MATCH_ACCEPT_TAC TRANSITIVE_STEPWISE_LT_EQ;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> (c <=> b)) ==> a /\\ b ==> c"))),2;
|miz}));;

let TRANSITIVE_STEPWISE_LE_EQ = Miz3_inline.prove
 (`!R. (!x. R x x) /\ (!x y z. R x y /\ R y z ==> R x z)
       ==> ((!m n. m <= n ==> R m n) <=> (!n. R n (SUC n)))`,
  ("@binding:arith.ml:1832:4:TRANSITIVE_STEPWISE_LE_EQ:0", {miz|!(R:num->num->bool).
    (!(x:num). (R:num->num->bool) (x:num) (x:num)) /\
    (!(x:num) (y:num) (z:num).
         (R:num->num->bool) (x:num) (y:num) /\
         (R:num->num->bool) (y:num) (z:num)
         ==> (R:num->num->bool) (x:num) (z:num))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num) ==> (R:num->num->bool) (m:num) (n:num)) =
        (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [1]
proof
  !(R:num->num->bool).
      (!(x:num) (y:num) (z:num).
           (R:num->num->bool) (x:num) (y:num) /\
           (R:num->num->bool) (y:num) (z:num)
           ==> (R:num->num->bool) (x:num) (z:num))
      ==> (!(x:num). (R:num->num->bool) (x:num) (x:num))
      ==> (!(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (R:num->num->bool) (m:num) (n:num)) =
          (!(n:num).
               (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [2]
  proof
    let R be num->num->bool;
    assume !(x:num) (y:num) (z:num).
               (R:num->num->bool) (x:num) (y:num) /\
               (R:num->num->bool) (y:num) (z:num)
               ==> (R:num->num->bool) (x:num) (z:num) [3];
    assume !(x:num). (R:num->num->bool) (x:num) (x:num) [4];
    (!(m:num) (n:num).
         (m:num) <= (n:num) ==> (R:num->num->bool) (m:num) (n:num))
    ==> (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE; LE_REFL]),4,3;
    (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num) ==> (R:num->num->bool) (m:num) (n:num)) [6]
    proof
      assume !(n:num).
                 (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)) [7];
      !(m:num) (n:num) (d:num).
          (n:num) = (m:num) + (d:num)
          ==> (R:num->num->bool) (m:num) ((m:num) + (d:num)) [8]
      proof
        let m be num;
        (R:num->num->bool) (m:num) (m:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,7;
        (R:num->num->bool) (m:num) ((m:num) + 0) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,7,9;
        !(d:num).
            (R:num->num->bool) (m:num) ((m:num) + (d:num))
            ==> (R:num->num->bool) (m:num)
                ((m:num) + (SUC:num->num) (d:num)) [11]
        proof
          let d be num;
          assume (R:num->num->bool) (m:num) ((m:num) + (d:num)) [12];
          (R:num->num->bool) (m:num)
          ((SUC:num->num) ((m:num) + (d:num))) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,7,12,13;
        !(d:num). (R:num->num->bool) (m:num) ((m:num) + (d:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),4,3,7,10,11;
        !(d:num) (n:num).
            (n:num) = (m:num) + (d:num)
            ==> (R:num->num->bool) (m:num) ((m:num) + (d:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL; ADD_CLAUSES]),4,3,7,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),4,3,7,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM]),4,3,7,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let TRANSITIVE_STEPWISE_LE = Miz3_inline.prove
 (`!R. (!x. R x x) /\ (!x y z. R x y /\ R y z ==> R x z) /\
       (!n. R n (SUC n))
       ==> !m n. m <= n ==> R m n`,
  ("@binding:arith.ml:1842:4:TRANSITIVE_STEPWISE_LE:0", {miz|!(R:num->num->bool).
    (!(x:num). (R:num->num->bool) (x:num) (x:num)) /\
    (!(x:num) (y:num) (z:num).
         (R:num->num->bool) (x:num) (y:num) /\
         (R:num->num->bool) (y:num) (z:num)
         ==> (R:num->num->bool) (x:num) (z:num)) /\
    (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num)))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num) ==> (R:num->num->bool) (m:num) (n:num)) [1]
proof
  let R be num->num->bool;
  (!(x:num). (R:num->num->bool) (x:num) (x:num)) /\
  (!(x:num) (y:num) (z:num).
       (R:num->num->bool) (x:num) (y:num) /\
       (R:num->num->bool) (y:num) (z:num)
       ==> (R:num->num->bool) (x:num) (z:num))
  ==> (!(m:num) (n:num).
           (m:num) <= (n:num) ==> (R:num->num->bool) (m:num) (n:num)) =
      (!(n:num). (R:num->num->bool) (n:num) ((SUC:num->num) (n:num))) [2]
    by MATCH_ACCEPT_TAC TRANSITIVE_STEPWISE_LE_EQ;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a /\\ a' ==> (c <=> b)) ==> a /\\ a' /\\ b ==> c"))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A couple of forms of Dependent Choice.                                    *)
(* ------------------------------------------------------------------------- *)

let DEPENDENT_CHOICE_FIXED = Miz3_inline.prove
 (`!P R a:A.
        P 0 a /\ (!n x. P n x ==> ?y. P (SUC n) y /\ R n x y)
        ==> ?f. f 0 = a /\ (!n. P n (f n)) /\ (!n. R n (f n) (f(SUC n)))`,
  ("@binding:arith.ml:1854:4:DEPENDENT_CHOICE_FIXED:0", {miz|!(P:num->A->bool) (R:num->A->A->bool) (a:A).
    (P:num->A->bool) 0 (a:A) /\
    (!(n:num) (x:A).
         (P:num->A->bool) (n:num) (x:A)
         ==> (?(y:A).
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                  (R:num->A->A->bool) (n:num) (x:A) (y:A)))
    ==> (?(f:num->A).
             (f:num->A) 0 = (a:A) /\
             (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
             (!(n:num).
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  ((f:num->A) ((SUC:num->num) (n:num))))) [1]
proof
  !(a:A) (P:num->A->bool) (R:num->A->A->bool).
      (!(n:num) (x:A).
           (P:num->A->bool) (n:num) (x:A)
           ==> (?(y:A).
                    (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                    (R:num->A->A->bool) (n:num) (x:A) (y:A)))
      ==> (P:num->A->bool) 0 (a:A)
      ==> (?(f:num->A).
               (f:num->A) 0 = (a:A) /\
               (!(n:num).
                    (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
               (!(n:num).
                    (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                    ((f:num->A) ((SUC:num->num) (n:num))))) [2]
  proof
    let a be A;
    let P be num->A->bool;
    let R be num->A->A->bool;
    assume !(n:num) (x:A).
               (P:num->A->bool) (n:num) (x:A)
               ==> (?(y:A).
                        (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                        (R:num->A->A->bool) (n:num) (x:A) (y:A)) [3];
    assume (P:num->A->bool) 0 (a:A) [4];
    !(f:num->A).
        (f:num->A) 0 = (a:A) /\
        (!(n:num).
             (f:num->A) ((SUC:num->num) (n:num)) =
             (@(y:A).
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  (y:A)))
        ==> (f:num->A) 0 = (a:A) /\
            (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
            (!(n:num).
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                 ((f:num->A) ((SUC:num->num) (n:num)))) [5]
    proof
      let f be num->A;
      (!(n:num).
           (f:num->A) ((SUC:num->num) (n:num)) =
           (@(y:A).
                (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                (R:num->A->A->bool) (n:num) ((f:num->A) (n:num)) (y:A)))
      ==> (f:num->A) 0 = (a:A)
      ==> (f:num->A) 0 = (a:A) /\
          (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
          (!(n:num).
               (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
               ((f:num->A) ((SUC:num->num) (n:num)))) [6]
      proof
        assume !(n:num).
                   (f:num->A) ((SUC:num->num) (n:num)) =
                   (@(y:A).
                        (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                        (R:num->A->A->bool) (n:num)
                        ((f:num->A) (n:num))
                        (y:A)) [7];
        assume (f:num->A) 0 = (a:A) [8];
        (P:num->A->bool) ((SUC:num->num) 0)
        (@(y:A).
             (P:num->A->bool) ((SUC:num->num) 0) (y:A) /\
             (R:num->A->A->bool) 0 ((f:num->A) 0) (y:A)) /\
        (R:num->A->A->bool) 0 ((f:num->A) 0)
        (@(y:A).
             (P:num->A->bool) ((SUC:num->num) 0) (y:A) /\
             (R:num->A->A->bool) 0 ((f:num->A) 0) (y:A)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7;
        !(n:num).
            (P:num->A->bool) ((SUC:num->num) (n:num))
            (@(y:A).
                 (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num)) (y:A)) /\
            (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
            (@(y:A).
                 (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num)) (y:A))
            ==> (P:num->A->bool)
                ((SUC:num->num) ((SUC:num->num) (n:num)))
                (@(y:A).
                     (P:num->A->bool)
                     ((SUC:num->num) ((SUC:num->num) (n:num)))
                     (y:A) /\
                     (R:num->A->A->bool) ((SUC:num->num) (n:num))
                     ((f:num->A) ((SUC:num->num) (n:num)))
                     (y:A)) /\
                (R:num->A->A->bool) ((SUC:num->num) (n:num))
                ((f:num->A) ((SUC:num->num) (n:num)))
                (@(y:A).
                     (P:num->A->bool)
                     ((SUC:num->num) ((SUC:num->num) (n:num)))
                     (y:A) /\
                     (R:num->A->A->bool) ((SUC:num->num) (n:num))
                     ((f:num->A) ((SUC:num->num) (n:num)))
                     (y:A)) [10]
        proof
          let n be num;
          assume (P:num->A->bool) ((SUC:num->num) (n:num))
                 (@(y:A).
                      (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                      (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                      (y:A)) /\
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                 (@(y:A).
                      (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                      (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                      (y:A)) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7,11;
        !(n:num).
            (P:num->A->bool) ((SUC:num->num) (n:num))
            (@(y:A).
                 (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num)) (y:A)) /\
            (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
            (@(y:A).
                 (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                 (R:num->A->A->bool) (n:num) ((f:num->A) (n:num)) (y:A)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,3,8,7,9,10;
        ((P:num->A->bool) 0 ((f:num->A) 0) /\
         (!(n:num).
              (P:num->A->bool) ((SUC:num->num) (n:num))
              ((f:num->A) ((SUC:num->num) (n:num))))) /\
        (!(n:num).
             (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
             (@(y:A).
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  (y:A))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [AND_FORALL_THM]),4,3,8,7,12;
        (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
        (!(n:num).
             (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
             (@(y:A).
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  (y:A))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [MESON [num_CASES] (parse_term "(!n. P n) <=> P 0 /\\ !n. P(SUC n)")]),4,3,8,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,7,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    (?(f:num->A).
         (f:num->A) 0 = (a:A) /\
         (!(n:num).
              (f:num->A) ((SUC:num->num) (n:num)) =
              (@(y:A).
                   (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                   (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                   (y:A))))
    ==> (?(f:num->A).
             (f:num->A) 0 = (a:A) /\
             (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
             (!(n:num).
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  ((f:num->A) ((SUC:num->num) (n:num))))) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 ((o) MP_TAC (prove_recursive_functions_exist num_RECURSION)
  (parse_term
     "f 0 = (a:A) /\\ (!n. f(SUC n) = @y. P (SUC n) y /\\ R n (f n) y)")),4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let DEPENDENT_CHOICE = Miz3_inline.prove
 (`!P R:num->A->A->bool.
        (?a. P 0 a) /\ (!n x. P n x ==> ?y. P (SUC n) y /\ R n x y)
        ==> ?f. (!n. P n (f n)) /\ (!n. R n (f n) (f(SUC n)))`,
  ("@binding:arith.ml:1866:4:DEPENDENT_CHOICE:0", {miz|!(P:num->A->bool) (R:num->A->A->bool).
    (?(a:A). (P:num->A->bool) 0 (a:A)) /\
    (!(n:num) (x:A).
         (P:num->A->bool) (n:num) (x:A)
         ==> (?(y:A).
                  (P:num->A->bool) ((SUC:num->num) (n:num)) (y:A) /\
                  (R:num->A->A->bool) (n:num) (x:A) (y:A)))
    ==> (?(f:num->A).
             (!(n:num). (P:num->A->bool) (n:num) ((f:num->A) (n:num))) /\
             (!(n:num).
                  (R:num->A->A->bool) (n:num) ((f:num->A) (n:num))
                  ((f:num->A) ((SUC:num->num) (n:num))))) [1] by MESON_TAC [DEPENDENT_CHOICE_FIXED];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion that elimimates every occurrence of `NUMERAL`, `BIT0`,         *)
(* `BIT1`, `_0` that is not part of a well-formed numeral.                   *)
(* ------------------------------------------------------------------------- *)

let BITS_ELIM_CONV : conv =
  let NUMERAL_pth = prove(`m = n <=> NUMERAL m = n`,REWRITE_TAC[NUMERAL])
  and ZERO_pth = GSYM (REWRITE_CONV[NUMERAL] `0`)
  and BIT0_pth,BIT1_pth = CONJ_PAIR
   (prove(`(m = n <=> BIT0 m = 2 * n) /\
           (m = n <=> BIT1 m = 2 * n + 1)`,
    CONJ_TAC THEN GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [BIT0; BIT1] THEN
    REWRITE_TAC[ADD1; EQ_ADD_RCANCEL; GSYM MULT_2] THEN
    REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    REWRITE_TAC[TWO; NOT_SUC]))
  and mvar,nvar = `m:num`,`n:num` in
  let rec BITS_ELIM_CONV : conv =
    fun tm -> match tm with
      Const("_0",_) -> ZERO_pth
    | Var _ | Const _ -> REFL tm
    | Comb(Const("NUMERAL",_),mtm) ->
        if is_numeral tm then REFL tm else
        let th = BITS_ELIM_CONV mtm in
        EQ_MP (INST[mtm,mvar;rand(concl th),nvar] NUMERAL_pth) th
    | Comb(Const("BIT0",_),mtm) ->
        let th = BITS_ELIM_CONV mtm in
        EQ_MP (INST [mtm,mvar;rand(concl th),nvar] BIT0_pth) th
    | Comb(Const("BIT1",_),mtm) ->
        let th = BITS_ELIM_CONV mtm in
        EQ_MP (INST [mtm,mvar;rand(concl th),nvar] BIT1_pth) th
    | Comb _ -> COMB_CONV BITS_ELIM_CONV tm
    | Abs _ -> ABS_CONV BITS_ELIM_CONV tm in
  BITS_ELIM_CONV;;

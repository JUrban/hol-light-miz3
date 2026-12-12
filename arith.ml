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
  ("@binding:arith.ml:52:4:ADD_0:0", {miz|forall m. m + 0 = m
proof
  0 + 0 = 0 [base] by ASM_REWRITE_TAC [ADD];
  now [step]
    let m be num;
    assume m + 0 = m [hyp];
    thus SUC m + 0 = SUC m by ASM_REWRITE_TAC [ADD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_SUC = Miz3_inline.prove
 (`!m n. m + (SUC n) = SUC(m + n)`,
  ("@binding:arith.ml:56:4:ADD_SUC:0", {miz|forall m n. m + SUC n = SUC (m + n)
proof
  forall n. 0 + SUC n = SUC (0 + n) [base] by ASM_REWRITE_TAC [ADD];
  now [step]
    let m be num;
    assume forall n. m + SUC n = SUC (m + n) [hyp];
    thus forall n. SUC m + SUC n = SUC (SUC m + n) by ASM_REWRITE_TAC [ADD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_CLAUSES = Miz3_inline.prove
 (`(!n. 0 + n = n) /\
   (!m. m + 0 = m) /\
   (!m n. (SUC m) + n = SUC(m + n)) /\
   (!m n. m + (SUC n) = SUC(m + n))`,
  ("@binding:arith.ml:60:4:ADD_CLAUSES:0", {miz|(forall n. 0 + n = n) /\
(forall m. m + 0 = m) /\
(forall m n. SUC m + n = SUC (m + n)) /\
(forall m n. m + SUC n = SUC (m + n)) by REWRITE_TAC [ADD; ADD_0; ADD_SUC];
|miz}));;

let ADD_SYM = Miz3_inline.prove
 (`!m n. m + n = n + m`,
  ("@binding:arith.ml:67:4:ADD_SYM:0", {miz|forall m n. m + n = n + m
proof
  forall n. 0 + n = n + 0 [base] by ASM_REWRITE_TAC [ADD_CLAUSES];
  now [step]
    let m be num;
    assume forall n. m + n = n + m [hyp];
    thus forall n. SUC m + n = n + SUC m by ASM_REWRITE_TAC [ADD_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_ASSOC = Miz3_inline.prove
 (`!m n p. m + (n + p) = (m + n) + p`,
  ("@binding:arith.ml:71:4:ADD_ASSOC:0", {miz|forall m n p. m + n + p = (m + n) + p
proof
  forall n p. 0 + n + p = (0 + n) + p [base] by ASM_REWRITE_TAC [ADD_CLAUSES];
  now [step]
    let m be num;
    assume forall n p. m + n + p = (m + n) + p [hyp];
    thus forall n p. SUC m + n + p = (SUC m + n) + p by ASM_REWRITE_TAC [ADD_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  ("@binding:arith.ml:75:4:ADD_AC:0", {miz|parameter n m p be num;
m + n = n + m /\ (m + n) + p = m + n + p /\ m + n + p = n + m + p by MESON_TAC [ADD_ASSOC; ADD_SYM];
|miz}));;

let ADD_EQ_0 = Miz3_inline.prove
 (`!m n. (m + n = 0) <=> (m = 0) /\ (n = 0)`,
  ("@binding:arith.ml:81:4:ADD_EQ_0:0", {miz|forall m n. m + n = 0 <=> m = 0 /\ n = 0
proof
  0 + 0 = 0 <=> 0 = 0 /\ 0 = 0 [branch] by REWRITE_TAC [ADD_CLAUSES; NOT_SUC];
  now [branch2]
    let n be num;
    thus 0 + SUC n = 0 <=> 0 = 0 /\ SUC n = 0 by REWRITE_TAC [ADD_CLAUSES; NOT_SUC];
  end;
  now [branch3]
    let m be num;
    thus SUC m + 0 = 0 <=> SUC m = 0 /\ 0 = 0 by REWRITE_TAC [ADD_CLAUSES; NOT_SUC];
  end;
  now [branch4]
    let m n be num;
    thus SUC m + SUC n = 0 <=> SUC m = 0 /\ SUC n = 0 by REWRITE_TAC [ADD_CLAUSES; NOT_SUC];
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n = m + p) <=> (n = p)`,
  ("@binding:arith.ml:85:4:EQ_ADD_LCANCEL:0", {miz|forall m n p. m + n = m + p <=> n = p
proof
  forall n p. 0 + n = 0 + p <=> n = p [base] by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ];
  now [step]
    let m be num;
    assume forall n p. m + n = m + p <=> n = p [hyp];
    thus forall n p. SUC m + n = SUC m + p <=> n = p by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p = n + p) <=> (m = n)`,
  ("@binding:arith.ml:89:4:EQ_ADD_RCANCEL:0", {miz|forall m n p. m + p = n + p <=> m = n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC EQ_ADD_LCANCEL);
|miz}));;

let EQ_ADD_LCANCEL_0 = Miz3_inline.prove
 (`!m n. (m + n = m) <=> (n = 0)`,
  ("@binding:arith.ml:93:4:EQ_ADD_LCANCEL_0:0", {miz|forall m n. m + n = m <=> n = 0
proof
  forall n. 0 + n = 0 <=> n = 0 [base] by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ];
  now [step]
    let m be num;
    assume forall n. m + n = m <=> n = 0 [hyp];
    thus forall n. SUC m + n = SUC m <=> n = 0 by ASM_REWRITE_TAC [ADD_CLAUSES; SUC_INJ], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EQ_ADD_RCANCEL_0 = Miz3_inline.prove
 (`!m n. (m + n = n) <=> (m = 0)`,
  ("@binding:arith.ml:97:4:EQ_ADD_RCANCEL_0:0", {miz|forall m n. m + n = n <=> m = 0 by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC EQ_ADD_LCANCEL_0);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now define "bitwise" binary representation of numerals.                   *)
(* ------------------------------------------------------------------------- *)

let BIT0 = Miz3_inline.prove
 (`!n. BIT0 n = n + n`,
  ("@binding:arith.ml:105:4:BIT0:0", {miz|forall n. BIT0 n = n + n
proof
  BIT0 0 = 0 + 0 [base] by ASM_REWRITE_TAC [BIT0_DEF; ADD_CLAUSES];
  now [step]
    let n be num;
    assume BIT0 n = n + n [hyp];
    thus BIT0 (SUC n) = SUC n + SUC n by ASM_REWRITE_TAC [BIT0_DEF; ADD_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BIT1 = Miz3_inline.prove
 (`!n. BIT1 n = SUC(n + n)`,
  ("@binding:arith.ml:109:4:BIT1:0", {miz|forall n. BIT1 n = SUC (n + n) by REWRITE_TAC [BIT1_DEF; BIT0];
|miz}));;

let BIT0_THM = Miz3_inline.prove
 (`!n. NUMERAL (BIT0 n) = NUMERAL n + NUMERAL n`,
  ("@binding:arith.ml:113:4:BIT0_THM:0", {miz|forall n. NUMERAL (BIT0 n) = NUMERAL n + NUMERAL n by REWRITE_TAC [NUMERAL; BIT0];
|miz}));;

let BIT1_THM = Miz3_inline.prove
 (`!n. NUMERAL (BIT1 n) = SUC(NUMERAL n + NUMERAL n)`,
  ("@binding:arith.ml:117:4:BIT1_THM:0", {miz|forall n. NUMERAL (BIT1 n) = SUC (NUMERAL n + NUMERAL n) by REWRITE_TAC [NUMERAL; BIT1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Following is handy before num_CONV arrives.                               *)
(* ------------------------------------------------------------------------- *)

let ONE = Miz3_inline.prove
 (`1 = SUC 0`,
  ("@binding:arith.ml:125:4:ONE:0", {miz|1 = SUC 0 by REWRITE_TAC [BIT1; REWRITE_RULE [NUMERAL] ADD_CLAUSES; NUMERAL];
|miz}));;

let TWO = Miz3_inline.prove
 (`2 = SUC 1`,
  ("@binding:arith.ml:129:4:TWO:0", {miz|2 = SUC 1 by REWRITE_TAC [BIT0; BIT1; REWRITE_RULE [NUMERAL] ADD_CLAUSES; NUMERAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* One immediate consequence.                                                *)
(* ------------------------------------------------------------------------- *)

let ADD1 = Miz3_inline.prove
 (`!m. SUC m = m + 1`,
  ("@binding:arith.ml:137:4:ADD1:0", {miz|forall m. SUC m = m + 1 by REWRITE_TAC [BIT1_THM; ADD_CLAUSES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let MULT = new_recursive_definition num_RECURSION
 `(!n. 0 * n = 0) /\
  (!m n. (SUC m) * n = (m * n) + n)`;;

let MULT_0 = Miz3_inline.prove
 (`!m. m * 0 = 0`,
  ("@binding:arith.ml:149:4:MULT_0:0", {miz|forall m. m * 0 = 0
proof
  0 * 0 = 0 [base] by ASM_REWRITE_TAC [MULT; ADD_CLAUSES];
  now [step]
    let m be num;
    assume m * 0 = 0 [hyp];
    thus SUC m * 0 = 0 by ASM_REWRITE_TAC [MULT; ADD_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MULT_SUC = Miz3_inline.prove
 (`!m n. m * (SUC n) = m + (m * n)`,
  ("@binding:arith.ml:153:4:MULT_SUC:0", {miz|forall m n. m * SUC n = m + m * n
proof
  forall n. 0 * SUC n = 0 + 0 * n [base] by ASM_REWRITE_TAC [MULT; ADD_CLAUSES; ADD_ASSOC];
  now [step]
    let m be num;
    assume forall n. m * SUC n = m + m * n [hyp];
    thus forall n. SUC m * SUC n = SUC m + SUC m * n by ASM_REWRITE_TAC [MULT; ADD_CLAUSES; ADD_ASSOC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MULT_CLAUSES = Miz3_inline.prove
 (`(!n. 0 * n = 0) /\
   (!m. m * 0 = 0) /\
   (!n. 1 * n = n) /\
   (!m. m * 1 = m) /\
   (!m n. (SUC m) * n = (m * n) + n) /\
   (!m n. m * (SUC n) = m + (m * n))`,
  ("@binding:arith.ml:157:4:MULT_CLAUSES:0", {miz|(forall n. 0 * n = 0) /\
(forall m. m * 0 = 0) /\
(forall n. 1 * n = n) /\
(forall m. m * 1 = m) /\
(forall m n. SUC m * n = m * n + n) /\
(forall m n. m * SUC n = m + m * n) by REWRITE_TAC [BIT1_THM; MULT; MULT_0; MULT_SUC; ADD_CLAUSES];
|miz}));;

let MULT_SYM = Miz3_inline.prove
 (`!m n. m * n = n * m`,
  ("@binding:arith.ml:166:4:MULT_SYM:0", {miz|forall m n. m * n = n * m
proof
  forall n. 0 * n = n * 0 [base] by ASM_REWRITE_TAC [MULT_CLAUSES; EQT_INTRO (SPEC_ALL ADD_SYM)];
  now [step]
    let m be num;
    assume forall n. m * n = n * m [hyp];
    thus forall n. SUC m * n = n * SUC m by ASM_REWRITE_TAC [MULT_CLAUSES; EQT_INTRO (SPEC_ALL ADD_SYM)], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LEFT_ADD_DISTRIB = Miz3_inline.prove
 (`!m n p. m * (n + p) = (m * n) + (m * p)`,
  ("@binding:arith.ml:170:4:LEFT_ADD_DISTRIB:0", {miz|forall m n p. m * (n + p) = m * n + m * p
proof
  let m be num;
  forall p. m * (0 + p) = m * 0 + m * p [base] by ASM_REWRITE_TAC [ADD; MULT_CLAUSES; ADD_ASSOC];
  now [step]
    let n be num;
    assume forall p. m * (n + p) = m * n + m * p [hyp];
    thus forall p. m * (SUC n + p) = m * SUC n + m * p by ASM_REWRITE_TAC [ADD; MULT_CLAUSES; ADD_ASSOC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let RIGHT_ADD_DISTRIB = Miz3_inline.prove
 (`!m n p. (m + n) * p = (m * p) + (n * p)`,
  ("@binding:arith.ml:174:4:RIGHT_ADD_DISTRIB:0", {miz|forall m n p. (m + n) * p = m * p + n * p by (ONCE_REWRITE_TAC [MULT_SYM] THEN MATCH_ACCEPT_TAC LEFT_ADD_DISTRIB);
|miz}));;

let MULT_ASSOC = Miz3_inline.prove
 (`!m n p. m * (n * p) = (m * n) * p`,
  ("@binding:arith.ml:178:4:MULT_ASSOC:0", {miz|forall m n p. m * n * p = (m * n) * p
proof
  forall n p. 0 * n * p = (0 * n) * p [base] by ASM_REWRITE_TAC [MULT_CLAUSES; RIGHT_ADD_DISTRIB];
  now [step]
    let m be num;
    assume forall n p. m * n * p = (m * n) * p [hyp];
    thus forall n p. SUC m * n * p = (SUC m * n) * p by ASM_REWRITE_TAC [MULT_CLAUSES; RIGHT_ADD_DISTRIB], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MULT_AC = Miz3_inline.prove
 (`(m * n = n * m) /\
   ((m * n) * p = m * (n * p)) /\
   (m * (n * p) = n * (m * p))`,
  ("@binding:arith.ml:182:4:MULT_AC:0", {miz|parameter n m p be num;
m * n = n * m /\ (m * n) * p = m * n * p /\ m * n * p = n * m * p by MESON_TAC [MULT_ASSOC; MULT_SYM];
|miz}));;

let MULT_EQ_0 = Miz3_inline.prove
 (`!m n. (m * n = 0) <=> (m = 0) \/ (n = 0)`,
  ("@binding:arith.ml:188:4:MULT_EQ_0:0", {miz|forall m n. m * n = 0 <=> m = 0 \/ n = 0
proof
  0 * 0 = 0 <=> 0 = 0 \/ 0 = 0 [branch] by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC];
  now [branch2]
    let n be num;
    thus 0 * SUC n = 0 <=> 0 = 0 \/ SUC n = 0 by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC];
  end;
  now [branch3]
    let m be num;
    thus SUC m * 0 = 0 <=> SUC m = 0 \/ 0 = 0 by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC];
  end;
  now [branch4]
    let m n be num;
    thus SUC m * SUC n = 0 <=> SUC m = 0 \/ SUC n = 0 by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; NOT_SUC];
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let EQ_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n = m * p) <=> (m = 0) \/ (n = p)`,
  ("@binding:arith.ml:192:4:EQ_MULT_LCANCEL:0", {miz|forall m n p. m * n = m * p <=> m = 0 \/ n = p
proof
  forall n p. 0 * n = 0 * p <=> 0 = 0 \/ n = p [base] by REWRITE_TAC [MULT_CLAUSES; NOT_SUC];
  now [step]
    let m be num;
    assume forall n p. m * n = m * p <=> m = 0 \/ n = p [hyp];
    thus forall n p. SUC m * n = SUC m * p <=> SUC m = 0 \/ n = p
    proof
      forall n p. m * n + n = m * p + p <=> n = p [sufficient]
      proof
        m * 0 + 0 = m * 0 + 0 <=> 0 = 0 [branch] by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC];
        now [branch2]
          let p be num;
          thus m * 0 + 0 = m * SUC p + SUC p <=> 0 = SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC];
        end;
        now [branch3]
          let n be num;
          thus m * SUC n + SUC n = m * 0 + 0 <=> SUC n = 0 by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC];
        end;
        now [branch4]
          let n p be num;
          assume forall p. m * n + n = m * p + p <=> n = p [hyp4];
          assume m * SUC n + SUC n = m * p + p <=> SUC n = p [hyp5];
          thus m * SUC n + SUC n = m * SUC p + SUC p <=> SUC n = SUC p by (ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_SUC; NOT_SUC] THEN ASM_REWRITE_TAC [SUC_INJ; GSYM ADD_ASSOC; EQ_ADD_LCANCEL]), hyp, hyp4, hyp5;
        end;
      qed by REPEAT INDUCT_TAC, hyp, branch, branch2, branch3, branch4;
    qed by REWRITE_TAC [MULT_CLAUSES; NOT_SUC], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EQ_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p = n * p) <=> (m = n) \/ (p = 0)`,
  ("@binding:arith.ml:199:4:EQ_MULT_RCANCEL:0", {miz|forall m n p. m * p = n * p <=> m = n \/ p = 0 by (ONCE_REWRITE_TAC [MULT_SYM; DISJ_SYM] THEN MATCH_ACCEPT_TAC EQ_MULT_LCANCEL);
|miz}));;

let MULT_2 = Miz3_inline.prove
 (`!n. 2 * n = n + n`,
  ("@binding:arith.ml:203:4:MULT_2:0", {miz|forall n. 2 * n = n + n
proof
  let n be num;
qed by REWRITE_TAC [BIT0_THM; MULT_CLAUSES; RIGHT_ADD_DISTRIB];
|miz}));;

let MULT_EQ_1 = Miz3_inline.prove
 (`!m n. (m * n = 1) <=> (m = 1) /\ (n = 1)`,
  ("@binding:arith.ml:207:4:MULT_EQ_1:0", {miz|forall m n. m * n = 1 <=> m = 1 /\ n = 1
proof
  forall n. 0 * n = 1 <=> 0 = 1 /\ n = 1 [base]
  proof
    0 * 0 = 1 <=> 0 = 1 /\ 0 = 1 [base2] by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC];
    now [step]
      let n be num;
      thus 0 * SUC n = 1 <=> 0 = 1 /\ SUC n = 1 by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC];
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let m be num;
    assume forall n. m * n = 1 <=> m = 1 /\ n = 1 [hyp2];
    thus forall n. SUC m * n = 1 <=> SUC m = 1 /\ n = 1
    proof
      SUC m * 0 = 1 <=> SUC m = 1 /\ 0 = 1 [base3] by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC];
      now [step3]
        let n be num;
        assume SUC m * n = 1 <=> SUC m = 1 /\ n = 1 [hyp3];
        thus SUC m * SUC n = 1 <=> SUC m = 1 /\ SUC n = 1
        proof
          SUC ((m + m * n) + n) = SUC 0 <=> SUC m = SUC 0 /\ SUC n = SUC 0 [sufficient] by (REWRITE_TAC [SUC_INJ; ADD_EQ_0; MULT_EQ_0] THEN CONV_TAC TAUT), hyp2, hyp3;
        qed by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; BIT0_THM; BIT1_THM; GSYM NOT_SUC], sufficient;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Exponentiation.                                                           *)
(* ------------------------------------------------------------------------- *)

let EXP = new_recursive_definition num_RECURSION
 `(!m. m EXP 0 = 1) /\
  (!m n. m EXP (SUC n) = m * (m EXP n))`;;

let EXP_EQ_0 = Miz3_inline.prove
 (`!m n. (m EXP n = 0) <=> (m = 0) /\ ~(n = 0)`,
  ("@binding:arith.ml:222:4:EXP_EQ_0:0", {miz|forall m n. m EXP n = 0 <=> m = 0 /\ ~(n = 0)
proof
  0 EXP 0 = 0 <=> 0 = 0 /\ ~(0 = 0) [branch] by ASM_REWRITE_TAC
    [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0];
  now [branch2]
    let n be num;
    thus 0 EXP SUC n = 0 <=> 0 = 0 /\ ~(SUC n = 0) by ASM_REWRITE_TAC
      [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0];
  end;
  now [branch3]
    let m be num;
    thus SUC m EXP 0 = 0 <=> SUC m = 0 /\ ~(0 = 0) by ASM_REWRITE_TAC
      [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0];
  end;
  now [branch4]
    let m n be num;
    assume SUC m EXP n = 0 <=> SUC m = 0 /\ ~(n = 0) [hyp4];
    thus SUC m EXP SUC n = 0 <=> SUC m = 0 /\ ~(SUC n = 0) by ASM_REWRITE_TAC
      [BIT1_THM; NOT_SUC; NOT_SUC; EXP; MULT_CLAUSES; ADD_CLAUSES; ADD_EQ_0], hyp4;
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let EXP_EQ_1 = Miz3_inline.prove
 (`!x n. x EXP n = 1 <=> x = 1 \/ n = 0`,
  ("@binding:arith.ml:227:4:EXP_EQ_1:0", {miz|forall x n. x EXP n = 1 <=> x = 1 \/ n = 0
proof
  let x be num;
  x EXP 0 = 1 <=> x = 1 \/ 0 = 0 [base] by ASM_REWRITE_TAC [EXP; MULT_EQ_1; NOT_SUC];
  now [step]
    let n be num;
    assume x EXP n = 1 <=> x = 1 \/ n = 0 [hyp];
    thus x EXP SUC n = 1 <=> x = 1 \/ SUC n = 0 by (ASM_REWRITE_TAC [EXP; MULT_EQ_1; NOT_SUC] THEN CONV_TAC TAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EXP_ZERO = Miz3_inline.prove
 (`!n. 0 EXP n = if n = 0 then 1 else 0`,
  ("@binding:arith.ml:232:4:EXP_ZERO:0", {miz|forall n. 0 EXP n = (if n = 0 then 1 else 0)
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1], case_hyp;
  suppose ~(n = 0) [case_hyp2];
  qed by ASM_REWRITE_TAC [EXP_EQ_0; EXP_EQ_1], case_hyp2;
end;
|miz}));;

let EXP_ADD = Miz3_inline.prove
 (`!m n p. m EXP (n + p) = (m EXP n) * (m EXP p)`,
  ("@binding:arith.ml:236:4:EXP_ADD:0", {miz|forall m n p. m EXP (n + p) = m EXP n * m EXP p
proof
  let m be num;
  let n be num;
  m EXP (n + 0) = m EXP n * m EXP 0 [base] by ASM_REWRITE_TAC [EXP; ADD_CLAUSES; MULT_CLAUSES; MULT_AC];
  now [step]
    let p be num;
    assume m EXP (n + p) = m EXP n * m EXP p [hyp];
    thus m EXP (n + SUC p) = m EXP n * m EXP SUC p by ASM_REWRITE_TAC [EXP; ADD_CLAUSES; MULT_CLAUSES; MULT_AC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EXP_ONE = Miz3_inline.prove
 (`!n. 1 EXP n = 1`,
  ("@binding:arith.ml:241:4:EXP_ONE:0", {miz|forall n. 1 EXP n = 1
proof
  1 EXP 0 = 1 [base] by ASM_REWRITE_TAC [EXP; MULT_CLAUSES];
  now [step]
    let n be num;
    assume 1 EXP n = 1 [hyp];
    thus 1 EXP SUC n = 1 by ASM_REWRITE_TAC [EXP; MULT_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EXP_1 = Miz3_inline.prove
 (`!n. n EXP 1 = n`,
  ("@binding:arith.ml:245:4:EXP_1:0", {miz|forall n. n EXP 1 = n by REWRITE_TAC [ONE; EXP; MULT_CLAUSES; ADD_CLAUSES];
|miz}));;

let EXP_2 = Miz3_inline.prove
 (`!n. n EXP 2 = n * n`,
  ("@binding:arith.ml:249:4:EXP_2:0", {miz|forall n. n EXP 2 = n * n by REWRITE_TAC [BIT0_THM; BIT1_THM; EXP; EXP_ADD; MULT_CLAUSES; ADD_CLAUSES];
|miz}));;

let MULT_EXP = Miz3_inline.prove
 (`!p m n. (m * n) EXP p = m EXP p * n EXP p`,
  ("@binding:arith.ml:253:4:MULT_EXP:0", {miz|forall p m n. (m * n) EXP p = m EXP p * n EXP p
proof
  forall m n. (m * n) EXP 0 = m EXP 0 * n EXP 0 [base] by ASM_REWRITE_TAC [EXP; MULT_CLAUSES; MULT_AC];
  now [step]
    let p be num;
    assume forall m n. (m * n) EXP p = m EXP p * n EXP p [hyp];
    thus forall m n. (m * n) EXP SUC p = m EXP SUC p * n EXP SUC p by ASM_REWRITE_TAC [EXP; MULT_CLAUSES; MULT_AC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EXP_MULT = Miz3_inline.prove
 (`!m n p. m EXP (n * p) = (m EXP n) EXP p`,
  ("@binding:arith.ml:257:4:EXP_MULT:0", {miz|forall m n p. m EXP (n * p) = m EXP n EXP p
proof
  let m be num;
  forall p. m EXP (0 * p) = m EXP 0 EXP p [base]
  proof
    forall p. 1 = 1 EXP p [sufficient]
    proof
      forall p. 1 EXP p = 1 [sufficient2]
      proof
        1 EXP 0 = 1 [base2] by ASM_REWRITE_TAC [EXP; MULT_CLAUSES];
        now [step]
          let p be num;
          assume 1 EXP p = 1 [hyp];
          thus 1 EXP SUC p = 1 by ASM_REWRITE_TAC [EXP; MULT_CLAUSES], hyp;
        end;
      qed by INDUCT_TAC, base2, step;
    qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient2;
  qed by ASM_REWRITE_TAC [EXP_ADD; EXP; MULT_CLAUSES], sufficient;
  now [step2]
    let n be num;
    assume forall p. m EXP (n * p) = m EXP n EXP p [hyp2];
    thus forall p. m EXP (SUC n * p) = m EXP SUC n EXP p
    proof
      forall p. m EXP n EXP p * m EXP p = (m * m EXP n) EXP p [sufficient3] by (REWRITE_TAC [MULT_EXP] THEN MATCH_ACCEPT_TAC MULT_SYM), hyp2;
    qed by ASM_REWRITE_TAC [EXP_ADD; EXP; MULT_CLAUSES], hyp2, sufficient3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let EXP_EXP = Miz3_inline.prove
 (`!x m n. (x EXP m) EXP n = x EXP (m * n)`,
  ("@binding:arith.ml:265:4:EXP_EXP:0", {miz|forall x m n. x EXP m EXP n = x EXP (m * n) by REWRITE_TAC [EXP_MULT];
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
  ("@binding:arith.ml:301:4:LE_SUC_LT:0", {miz|forall m n. SUC m <= n <=> m < n
proof
  let m be num;
  SUC m <= 0 <=> m < 0 [base] by ASM_REWRITE_TAC [LE; LT; NOT_SUC; SUC_INJ];
  now [step]
    let n be num;
    assume SUC m <= n <=> m < n [hyp];
    thus SUC m <= SUC n <=> m < SUC n by ASM_REWRITE_TAC [LE; LT; NOT_SUC; SUC_INJ], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_SUC_LE = Miz3_inline.prove
 (`!m n. (m < SUC n) <=> (m <= n)`,
  ("@binding:arith.ml:305:4:LT_SUC_LE:0", {miz|forall m n. m < SUC n <=> m <= n
proof
  let m be num;
  m < SUC 0 <=> m <= 0 [base]
  proof
    m = 0 \/ m < 0 <=> m = 0 [sufficient] by REWRITE_TAC [LT];
  qed by ONCE_REWRITE_TAC [LT; LE], sufficient;
  now [step]
    let n be num;
    assume m < SUC n <=> m <= n [hyp];
    thus m < SUC (SUC n) <=> m <= SUC n by (ONCE_REWRITE_TAC [LT; LE] THEN ASM_REWRITE_TAC []), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LE_SUC = Miz3_inline.prove
 (`!m n. (SUC m <= SUC n) <=> (m <= n)`,
  ("@binding:arith.ml:310:4:LE_SUC:0", {miz|forall m n. SUC m <= SUC n <=> m <= n by REWRITE_TAC [LE_SUC_LT; LT_SUC_LE];
|miz}));;

let LT_SUC = Miz3_inline.prove
 (`!m n. (SUC m < SUC n) <=> (m < n)`,
  ("@binding:arith.ml:314:4:LT_SUC:0", {miz|forall m n. SUC m < SUC n <=> m < n by REWRITE_TAC [LT_SUC_LE; LE_SUC_LT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Base cases.                                                               *)
(* ------------------------------------------------------------------------- *)

let LE_0 = Miz3_inline.prove
 (`!n. 0 <= n`,
  ("@binding:arith.ml:322:4:LE_0:0", {miz|forall n. 0 <= n
proof
  0 <= 0 [base] by ASM_REWRITE_TAC [LE];
  now [step]
    let n be num;
    assume 0 <= n [hyp];
    thus 0 <= SUC n by ASM_REWRITE_TAC [LE], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_0 = Miz3_inline.prove
 (`!n. 0 < SUC n`,
  ("@binding:arith.ml:326:4:LT_0:0", {miz|forall n. 0 < SUC n by REWRITE_TAC [LT_SUC_LE; LE_0];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexivity.                                                              *)
(* ------------------------------------------------------------------------- *)

let LE_REFL = Miz3_inline.prove
 (`!n. n <= n`,
  ("@binding:arith.ml:334:4:LE_REFL:0", {miz|forall n. n <= n
proof
  0 <= 0 [base] by REWRITE_TAC [LE];
  now [step]
    let n be num;
    thus SUC n <= SUC n by REWRITE_TAC [LE];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_REFL = Miz3_inline.prove
 (`!n. ~(n < n)`,
  ("@binding:arith.ml:338:4:LT_REFL:0", {miz|forall n. ~(n < n)
proof
  ~(0 < 0) [base] by REWRITE_TAC [LT];
  now [step]
    let n be num;
    assume ~(n < n) [hyp];
    thus ~(SUC n < SUC n) by ASM_REWRITE_TAC [LT_SUC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_IMP_NE = Miz3_inline.prove
 (`!m n:num. m < n ==> ~(m = n)`,
  ("@binding:arith.ml:342:4:LT_IMP_NE:0", {miz|forall m n. m < n ==> ~(m = n) by MESON_TAC [LT_REFL];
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
      ==> (!(n:num).
               ((m:num) <= (n:num) /\ (n:num) <= (m:num)) =
               (m:num) =
               (n:num))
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
      ==> (!(n:num). ~((m:num) < (n:num) /\ (n:num) < (m:num)))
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
      ==> (!(n:num). ~((m:num) <= (n:num) /\ (n:num) < (m:num)))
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
  ("@binding:arith.ml:364:4:LTE_ANTISYM:0", {miz|forall m n. ~(m < n /\ n <= m) by (ONCE_REWRITE_TAC [CONJ_SYM] THEN REWRITE_TAC [LET_ANTISYM]);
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
      ==> (!(p:num).
               0 <= (n:num) /\ (n:num) <= (p:num) ==> 0 <= (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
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
      ==> (!(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) <= (p:num))
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) <= (p:num))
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
      ==> (!(p:num). 0 < (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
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
      ==> (!(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(p:num). 0 <= (n:num) /\ (n:num) < (p:num) ==> 0 < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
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
      ==> (!(p:num).
               (SUC:num->num) (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p:num).
               (m:num) <= (n:num) /\ (n:num) < (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(p:num). 0 < (n:num) /\ (n:num) <= (p:num) ==> 0 < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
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
      ==> (!(p:num).
               (SUC:num->num) (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (SUC:num->num) (m:num) < (p:num))
      ==> (!(n:num) (p:num).
               (m:num) < (n:num) /\ (n:num) <= (p:num)
               ==> (m:num) < (p:num))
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
      ==> (!(n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num))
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
      ==> (!(n:num).
               (m:num) < (n:num) \/
               (n:num) < (m:num) \/
               (m:num) = (n:num))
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
      ==> (!(n:num). (m:num) <= (n:num) \/ (n:num) < (m:num))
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
  ("@binding:arith.ml:411:4:LTE_CASES:0", {miz|forall m n. m < n \/ n <= m by (ONCE_REWRITE_TAC [DISJ_SYM] THEN MATCH_ACCEPT_TAC LET_CASES);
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
      ==> (!(n:num).
               ((m:num) <= (n:num)) =
               ((m:num) < (n:num) \/ (m:num) = (n:num)))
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
  ("@binding:arith.ml:425:4:LT_LE:0", {miz|forall m n. m < n <=> m <= n /\ ~(m = n)
proof
  forall m n. m < n <=> (m < n \/ m = n) /\ ~(m = n) [sufficient]
  proof
    let m n be num;
    now [forward]
      assume m < n [hyp];
      thus (m < n \/ m = n) /\ ~(m = n)
      proof
        ~(m = n) [sufficient2]
        proof
          now [sufficient3]
            assume n < n [hyp2];
            thus false
            proof
              n < n ==> false [sufficient4] by REWRITE_TAC [LT_REFL];
            qed by MATCH_MP_TAC, sufficient4, hyp2;
          end;
        qed by DISCH_THEN SUBST_ALL_TAC, hyp, sufficient3;
      qed by ASM_REWRITE_TAC [], hyp, sufficient2;
    end;
    (m < n \/ m = n) /\ ~(m = n) ==> m < n [backward]
    proof
      now [sufficient5]
        assume m = n [hyp3];
        thus ~(m = n) ==> m < n by ASM_REWRITE_TAC [], hyp3;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), sufficient5;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [LE_LT], sufficient;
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
      ==> (!(n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)))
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
      ==> (!(n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)))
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
  ("@binding:arith.ml:447:4:LT_IMP_LE:0", {miz|forall m n. m < n ==> m <= n by (REWRITE_TAC [LT_LE] THEN REPEAT STRIP_TAC);
|miz}));;

let EQ_IMP_LE = Miz3_inline.prove
 (`!m n. (m = n) ==> m <= n`,
  ("@binding:arith.ml:451:4:EQ_IMP_LE:0", {miz|forall m n. m = n ==> m <= n
proof
  let m n be num;
  assume m = n [hyp];
qed by ASM_REWRITE_TAC [LE_REFL], hyp;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Often useful to shuffle between different versions of "0 < n".            *)
(* ------------------------------------------------------------------------- *)

let LT_NZ = Miz3_inline.prove
 (`!n. 0 < n <=> ~(n = 0)`,
  ("@binding:arith.ml:459:4:LT_NZ:0", {miz|forall n. 0 < n <=> ~(n = 0)
proof
  0 < 0 <=> ~(0 = 0) [base] by ASM_REWRITE_TAC [NOT_SUC; LT; EQ_SYM_EQ];
  now [step]
    let n be num;
    assume 0 < n <=> ~(n = 0) [hyp];
    thus 0 < SUC n <=> ~(SUC n = 0) by (ASM_REWRITE_TAC [NOT_SUC; LT; EQ_SYM_EQ] THEN CONV_TAC TAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LE_1 = Miz3_inline.prove
 (`(!n. ~(n = 0) ==> 0 < n) /\
   (!n. ~(n = 0) ==> 1 <= n) /\
   (!n. 0 < n ==> ~(n = 0)) /\
   (!n. 0 < n ==> 1 <= n) /\
   (!n. 1 <= n ==> 0 < n) /\
   (!n. 1 <= n ==> ~(n = 0))`,
  ("@binding:arith.ml:464:4:LE_1:0", {miz|(forall n. ~(n = 0) ==> 0 < n) /\
(forall n. ~(n = 0) ==> 1 <= n) /\
(forall n. 0 < n ==> ~(n = 0)) /\
(forall n. 0 < n ==> 1 <= n) /\
(forall n. 1 <= n ==> 0 < n) /\
(forall n. 1 <= n ==> ~(n = 0)) by REWRITE_TAC [LT_NZ; GSYM NOT_LT; ONE; LT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Relate the orderings to arithmetic operations.                            *)
(* ------------------------------------------------------------------------- *)

let LE_EXISTS = Miz3_inline.prove
 (`!m n. (m <= n) <=> (?d. n = m + d)`,
  ("@binding:arith.ml:477:4:LE_EXISTS:0", {miz|forall m n. m <= n <=> (exists d. n = m + d)
proof
  let m be num;
  m <= 0 <=> (exists d. 0 = m + d) [base]
  proof
    m = 0 <=> (exists d. 0 = m + d) [sufficient] by (REWRITE_TAC [CONV_RULE (LAND_CONV SYM_CONV) (SPEC_ALL ADD_EQ_0)] THEN REWRITE_TAC [RIGHT_EXISTS_AND_THM; EXISTS_REFL]);
  qed by ASM_REWRITE_TAC [LE], sufficient;
  now [step]
    let n be num;
    assume m <= n <=> (exists d. n = m + d) [hyp];
    thus m <= SUC n <=> (exists d. SUC n = m + d)
    proof
      m = SUC n \/ (exists d. n = m + d) <=> (exists d. SUC n = m + d) [sufficient2]
      proof
        m = SUC n \/ (exists d. n = m + d) ==> (exists d. SUC n = m + d) [forward]
        proof
          exists d. SUC n = SUC n + d [first]
          proof
            take 0;
          qed by REWRITE_TAC [ADD_CLAUSES];
          (exists d. n = m + d) ==> (exists d. SUC n = m + d) [second]
          proof
            now [sufficient3]
              let d be num;
              thus exists d'. SUC (m + d) = m + d'
              proof
                take SUC d;
              qed by REWRITE_TAC [ADD_CLAUSES];
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC), hyp, sufficient3;
        qed by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC), hyp, first, second;
        (exists d. SUC n = m + d) ==> m = SUC n \/ (exists d. n = m + d) [backward]
        proof
          forall d. SUC n = m + d ==> m = SUC n \/ (exists d. n = m + d) [sufficient4]
          proof
            SUC n = m + 0 ==> m = SUC n \/ (exists d. n = m + d) [base2]
            proof
              SUC n = m ==> m = SUC n \/ (exists d. n = m + d) [sufficient5] by (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC []), hyp;
            qed by REWRITE_TAC [ADD_CLAUSES; SUC_INJ], sufficient5;
            now [step2]
              let d be num;
              assume SUC n = m + d ==> m = SUC n \/ (exists d. n = m + d) [hyp2];
              thus SUC n = m + SUC d ==> m = SUC n \/ (exists d. n = m + d)
              proof
                m = SUC (m + d) \/ (exists d'. m + d = m + d') [sufficient7] by (DISJ2_TAC THEN REWRITE_TAC [EQ_ADD_LCANCEL; GSYM EXISTS_REFL]), hyp, hyp2;
                n = m + d ==> m = SUC n \/ (exists d. n = m + d) [sufficient6] by DISCH_THEN SUBST1_TAC, hyp, hyp2, sufficient7;
              qed by REWRITE_TAC [ADD_CLAUSES; SUC_INJ], sufficient6;
            end;
          qed by INDUCT_TAC, base2, step2;
        qed by ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient4;
      qed by EQ_TAC, forward, backward;
    qed by ASM_REWRITE_TAC [LE], hyp, sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_EXISTS = Miz3_inline.prove
 (`!m n. (m < n) <=> (?d. n = m + SUC d)`,
  ("@binding:arith.ml:492:4:LT_EXISTS:0", {miz|forall m n. m < n <=> (exists d. n = m + SUC d)
proof
  let m be num;
  m < 0 <=> (exists d. 0 = m + SUC d) [base] by REWRITE_TAC [LT; ADD_CLAUSES; GSYM NOT_SUC];
  now [step]
    let n be num;
    assume m < n <=> (exists d. n = m + SUC d) [hyp];
    thus m < SUC n <=> (exists d. SUC n = m + SUC d)
    proof
      m = n \/ m < n <=> (exists d. SUC n = SUC (m + d)) [sufficient]
      proof
        m = n \/ (exists d. n = m + SUC d) <=> (exists d. n = m + d) [sufficient2]
        proof
          m = n \/ (exists d. n = m + SUC d) ==> (exists d. n = m + d) [forward]
          proof
            exists d. n = n + d [first]
            proof
              take 0;
            qed by REWRITE_TAC [ADD_CLAUSES];
            (exists d. n = m + SUC d) ==> (exists d. n = m + d) [second]
            proof
              now [sufficient3]
                let d be num;
                thus exists d'. m + SUC d = m + d'
                proof
                  take SUC d;
                qed by REWRITE_TAC [ADD_CLAUSES];
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC), hyp, sufficient3;
          qed by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC), hyp, first, second;
          (exists d. n = m + d) ==> m = n \/ (exists d. n = m + SUC d) [backward]
          proof
            forall d. n = m + d ==> m = n \/ (exists d. n = m + SUC d) [sufficient4]
            proof
              n = m + 0 ==> m = n \/ (exists d. n = m + SUC d) [base2]
              proof
                n = m ==> m = n \/ (exists d. n = SUC (m + d)) [sufficient5] by (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC []), hyp;
              qed by REWRITE_TAC [ADD_CLAUSES; SUC_INJ], sufficient5;
              now [step2]
                let d be num;
                assume n = m + d ==> m = n \/ (exists d. n = m + SUC d) [hyp2];
                thus n = m + SUC d ==> m = n \/ (exists d. n = m + SUC d)
                proof
                  m = SUC (m + d) \/ (exists d'. SUC (m + d) = SUC (m + d')) [sufficient7] by (DISJ2_TAC THEN REWRITE_TAC [SUC_INJ; EQ_ADD_LCANCEL; GSYM EXISTS_REFL]), hyp, hyp2;
                  n = SUC (m + d) ==> m = n \/ (exists d. n = SUC (m + d)) [sufficient6] by DISCH_THEN SUBST1_TAC, hyp, hyp2, sufficient7;
                qed by REWRITE_TAC [ADD_CLAUSES; SUC_INJ], sufficient6;
              end;
            qed by INDUCT_TAC, base2, step2;
          qed by ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient4;
        qed by EQ_TAC, forward, backward;
      qed by ASM_REWRITE_TAC [SUC_INJ], hyp, sufficient2;
    qed by REWRITE_TAC [LT; ADD_CLAUSES; GSYM NOT_SUC], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Interaction with addition.                                                *)
(* ------------------------------------------------------------------------- *)

let LE_ADD = Miz3_inline.prove
 (`!m n. m <= m + n`,
  ("@binding:arith.ml:509:4:LE_ADD:0", {miz|forall m n. m <= m + n
proof
  let m be num;
  m <= m + 0 [base] by ASM_REWRITE_TAC [LE; ADD_CLAUSES; LE_REFL];
  now [step]
    let n be num;
    assume m <= m + n [hyp];
    thus m <= m + SUC n by ASM_REWRITE_TAC [LE; ADD_CLAUSES; LE_REFL], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LE_ADDR = Miz3_inline.prove
 (`!m n. n <= m + n`,
  ("@binding:arith.ml:514:4:LE_ADDR:0", {miz|forall m n. n <= m + n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC LE_ADD);
|miz}));;

let LT_ADD = Miz3_inline.prove
 (`!m n. (m < m + n) <=> (0 < n)`,
  ("@binding:arith.ml:518:4:LT_ADD:0", {miz|forall m n. m < m + n <=> 0 < n
proof
  forall n. 0 < 0 + n <=> 0 < n [base] by ASM_REWRITE_TAC [ADD_CLAUSES; LT_SUC];
  now [step]
    let m be num;
    assume forall n. m < m + n <=> 0 < n [hyp];
    thus forall n. SUC m < SUC m + n <=> 0 < n by ASM_REWRITE_TAC [ADD_CLAUSES; LT_SUC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_ADDR = Miz3_inline.prove
 (`!m n. (n < m + n) <=> (0 < m)`,
  ("@binding:arith.ml:522:4:LT_ADDR:0", {miz|forall m n. n < m + n <=> 0 < m by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC LT_ADD);
|miz}));;

let LE_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) <= (m + p) <=> n <= p`,
  ("@binding:arith.ml:526:4:LE_ADD_LCANCEL:0", {miz|forall m n p. m + n <= m + p <=> n <= p by REWRITE_TAC [LE_EXISTS; GSYM ADD_ASSOC; EQ_ADD_LCANCEL];
|miz}));;

let LE_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) <= (n + p) <=> (m <= n)`,
  ("@binding:arith.ml:530:4:LE_ADD_RCANCEL:0", {miz|forall m n p. m + p <= n + p <=> m <= n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC LE_ADD_LCANCEL);
|miz}));;

let LT_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) < (m + p) <=> n < p`,
  ("@binding:arith.ml:534:4:LT_ADD_LCANCEL:0", {miz|forall m n p. m + n < m + p <=> n < p by REWRITE_TAC [LT_EXISTS; GSYM ADD_ASSOC; EQ_ADD_LCANCEL; SUC_INJ];
|miz}));;

let LT_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) < (n + p) <=> (m < n)`,
  ("@binding:arith.ml:538:4:LT_ADD_RCANCEL:0", {miz|forall m n p. m + p < n + p <=> m < n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC LT_ADD_LCANCEL);
|miz}));;

let LE_ADD2 = Miz3_inline.prove
 (`!m n p q. m <= p /\ n <= q ==> m + n <= p + q`,
  ("@binding:arith.ml:542:4:LE_ADD2:0", {miz|forall m n p q. m <= p /\ n <= q ==> m + n <= p + q
proof
  let m n p q be num;
  (exists d. p = m + d) /\ (exists d. q = n + d)
  ==> (exists d. p + q = (m + n) + d) [sufficient]
  proof
    assume (exists d. p = m + d) /\ (exists d. q = n + d) [given];
    consider a such that p = m + a [given_fact] by MESON_TAC, given;
    consider b such that q = n + b [given_fact2] by MESON_TAC, given;
    take a + b;
  qed by ASM_REWRITE_TAC [ADD_AC], given_fact, given_fact2;
qed by REWRITE_TAC [LE_EXISTS], sufficient;
|miz}));;

let LET_ADD2 = Miz3_inline.prove
 (`!m n p q. m <= p /\ n < q ==> m + n < p + q`,
  ("@binding:arith.ml:549:4:LET_ADD2:0", {miz|forall m n p q. m <= p /\ n < q ==> m + n < p + q
proof
  let m n p q be num;
  (exists d. p = m + d) /\ (exists d. q = n + SUC d)
  ==> (exists d. p + q = (m + n) + SUC d) [sufficient]
  proof
    assume (exists d. p = m + d) /\ (exists d. q = n + SUC d) [given];
    consider a such that p = m + a [given_fact] by MESON_TAC, given;
    consider b such that q = n + SUC b [given_fact2] by MESON_TAC, given;
    take a + b;
  qed by ASM_REWRITE_TAC [SUC_INJ; ADD_CLAUSES; ADD_AC], given_fact, given_fact2;
qed by REWRITE_TAC [LE_EXISTS; LT_EXISTS], sufficient;
|miz}));;

let LTE_ADD2 = Miz3_inline.prove
 (`!m n p q. m < p /\ n <= q ==> m + n < p + q`,
  ("@binding:arith.ml:556:4:LTE_ADD2:0", {miz|forall m n p q. m < p /\ n <= q ==> m + n < p + q by (ONCE_REWRITE_TAC [ADD_SYM; CONJ_SYM] THEN MATCH_ACCEPT_TAC LET_ADD2);
|miz}));;

let LT_ADD2 = Miz3_inline.prove
 (`!m n p q. m < p /\ n < q ==> m + n < p + q`,
  ("@binding:arith.ml:561:4:LT_ADD2:0", {miz|forall m n p q. m < p /\ n < q ==> m + n < p + q
proof
  let m n p q be num;
  assume m < p /\ n < q [hyp];
  n <= q [sufficient2] by MATCH_MP_TAC LT_IMP_LE, hyp;
  m < p /\ n <= q [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC LTE_ADD2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And multiplication.                                                       *)
(* ------------------------------------------------------------------------- *)

let LT_MULT = Miz3_inline.prove
 (`!m n. (0 < m * n) <=> (0 < m) /\ (0 < n)`,
  ("@binding:arith.ml:571:4:LT_MULT:0", {miz|forall m n. 0 < m * n <=> 0 < m /\ 0 < n
proof
  0 < 0 * 0 <=> 0 < 0 /\ 0 < 0 [branch] by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0];
  now [branch2]
    let n be num;
    thus 0 < 0 * SUC n <=> 0 < 0 /\ 0 < SUC n by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0];
  end;
  now [branch3]
    let m be num;
    thus 0 < SUC m * 0 <=> 0 < SUC m /\ 0 < 0 by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0];
  end;
  now [branch4]
    let m n be num;
    thus 0 < SUC m * SUC n <=> 0 < SUC m /\ 0 < SUC n by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_0];
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let LE_MULT2 = Miz3_inline.prove
 (`!m n p q. m <= n /\ p <= q ==> m * p <= n * q`,
  ("@binding:arith.ml:575:4:LE_MULT2:0", {miz|forall m n p q. m <= n /\ p <= q ==> m * p <= n * q
proof
  let m n p q be num;
  (exists d. n = m + d) /\ (exists d. q = p + d)
  ==> (exists d. n * q = m * p + d) [sufficient]
  proof
    assume (exists d. n = m + d) /\ (exists d. q = p + d) [given];
    consider a such that n = m + a [given_fact] by MESON_TAC, given;
    consider b such that q = p + b [given_fact2] by MESON_TAC, given;
    take a * p + m * b + a * b;
  qed by (ASM_REWRITE_TAC [LEFT_ADD_DISTRIB] THEN REWRITE_TAC [LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; ADD_ASSOC]), given_fact, given_fact2;
qed by REWRITE_TAC [LE_EXISTS], sufficient;
|miz}));;

let LT_LMULT = Miz3_inline.prove
 (`!m n p. ~(m = 0) /\ n < p ==> m * n < m * p`,
  ("@binding:arith.ml:584:4:LT_LMULT:0", {miz|forall m n p. ~(m = 0) /\ n < p ==> m * n < m * p
proof
  let m n p be num;
  ~(m = 0) /\ n <= p /\ ~(n = p) ==> m * n <= m * p /\ ~(m * n = m * p) [sufficient]
  proof
    assume ~(m = 0) /\ n <= p /\ ~(n = p) [hyp];
    thus m * n <= m * p
    proof
      m <= m /\ n <= p [sufficient2] by ASM_REWRITE_TAC [LE_REFL], hyp;
    qed by MATCH_MP_TAC LE_MULT2, sufficient2;
    thus ~(m * n = m * p) by ASM_REWRITE_TAC [EQ_MULT_LCANCEL], hyp;
  end;
qed by REWRITE_TAC [LT_LE], sufficient;
|miz}));;

let LE_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n) <= (m * p) <=> (m = 0) \/ n <= p`,
  ("@binding:arith.ml:590:4:LE_MULT_LCANCEL:0", {miz|forall m n p. m * n <= m * p <=> m = 0 \/ n <= p
proof
  0 * 0 <= 0 * 0 <=> 0 = 0 \/ 0 <= 0 [branch] by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  now [branch2]
    let p be num;
    thus 0 * 0 <= 0 * SUC p <=> 0 = 0 \/ 0 <= SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  end;
  now [branch3]
    let n be num;
    thus 0 * SUC n <= 0 * 0 <=> 0 = 0 \/ SUC n <= 0 by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  end;
  now [branch4]
    let n p be num;
    thus 0 * SUC n <= 0 * SUC p <=> 0 = 0 \/ SUC n <= SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  end;
  now [branch5]
    let m be num;
    thus SUC m * 0 <= SUC m * 0 <=> SUC m = 0 \/ 0 <= 0 by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  end;
  now [branch6]
    let m p be num;
    thus SUC m * 0 <= SUC m * SUC p <=> SUC m = 0 \/ 0 <= SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC];
  end;
  now [branch7]
    let m n be num;
    assume forall n p. m * n <= m * p <=> m = 0 \/ n <= p [hyp8];
    assume forall p. SUC m * n <= SUC m * p <=> SUC m = 0 \/ n <= p [hyp9];
    thus SUC m * SUC n <= SUC m * 0 <=> SUC m = 0 \/ SUC n <= 0
    proof
      SUC ((m + m * n) + n) <= 0 <=> SUC n <= 0 [sufficient] by (REWRITE_TAC [LE; LE_ADD_LCANCEL; GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]), hyp8, hyp9;
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC], hyp8, hyp9, sufficient;
  end;
  now [branch8]
    let m n p be num;
    assume forall n p. m * n <= m * p <=> m = 0 \/ n <= p [hyp10];
    assume forall p. SUC m * n <= SUC m * p <=> SUC m = 0 \/ n <= p [hyp11];
    assume SUC m * SUC n <= SUC m * p <=> SUC m = 0 \/ SUC n <= p [hyp12];
    thus SUC m * SUC n <= SUC m * SUC p <=> SUC m = 0 \/ SUC n <= SUC p
    proof
      (m + m * n) + n <= (m + m * p) + p <=> n <= p [sufficient3] by (REWRITE_TAC [LE; LE_ADD_LCANCEL; GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]), hyp10, hyp11, hyp12;
      SUC ((m + m * n) + n) <= SUC ((m + m * p) + p) <=> SUC n <= SUC p [sufficient2] by REWRITE_TAC [LE_SUC], sufficient3;
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE_REFL; LE_0; NOT_SUC], hyp10, hyp11, hyp12, sufficient2;
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
|miz}));;

let LE_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p) <= (n * p) <=> (m <= n) \/ (p = 0)`,
  ("@binding:arith.ml:598:4:LE_MULT_RCANCEL:0", {miz|forall m n p. m * p <= n * p <=> m <= n \/ p = 0 by (ONCE_REWRITE_TAC [MULT_SYM; DISJ_SYM] THEN MATCH_ACCEPT_TAC LE_MULT_LCANCEL);
|miz}));;

let LT_MULT_LCANCEL = Miz3_inline.prove
 (`!m n p. (m * n) < (m * p) <=> ~(m = 0) /\ n < p`,
  ("@binding:arith.ml:603:4:LT_MULT_LCANCEL:0", {miz|forall m n p. m * n < m * p <=> ~(m = 0) /\ n < p
proof
  0 * 0 < 0 * 0 <=> ~(0 = 0) /\ 0 < 0 [branch] by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  now [branch2]
    let p be num;
    thus 0 * 0 < 0 * SUC p <=> ~(0 = 0) /\ 0 < SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  end;
  now [branch3]
    let n be num;
    thus 0 * SUC n < 0 * 0 <=> ~(0 = 0) /\ SUC n < 0 by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  end;
  now [branch4]
    let n p be num;
    thus 0 * SUC n < 0 * SUC p <=> ~(0 = 0) /\ SUC n < SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  end;
  now [branch5]
    let m be num;
    thus SUC m * 0 < SUC m * 0 <=> ~(SUC m = 0) /\ 0 < 0 by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  end;
  now [branch6]
    let m p be num;
    thus SUC m * 0 < SUC m * SUC p <=> ~(SUC m = 0) /\ 0 < SUC p by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC];
  end;
  now [branch7]
    let m n be num;
    assume forall n p. m * n < m * p <=> ~(m = 0) /\ n < p [hyp8];
    assume forall p. SUC m * n < SUC m * p <=> ~(SUC m = 0) /\ n < p [hyp9];
    thus SUC m * SUC n < SUC m * 0 <=> ~(SUC m = 0) /\ SUC n < 0
    proof
      SUC ((m + m * n) + n) < 0 <=> SUC n < 0 [sufficient] by REWRITE_TAC [LT; LT_ADD_LCANCEL; GSYM ADD_ASSOC];
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC], hyp8, hyp9, sufficient;
  end;
  now [branch8]
    let m n p be num;
    assume forall n p. m * n < m * p <=> ~(m = 0) /\ n < p [hyp10];
    assume forall p. SUC m * n < SUC m * p <=> ~(SUC m = 0) /\ n < p [hyp11];
    assume SUC m * SUC n < SUC m * p <=> ~(SUC m = 0) /\ SUC n < p [hyp12];
    thus SUC m * SUC n < SUC m * SUC p <=> ~(SUC m = 0) /\ SUC n < SUC p
    proof
      (m + m * n) + n < (m + m * p) + p <=> n < p [sufficient3] by (REWRITE_TAC [LT; LT_ADD_LCANCEL; GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC [GSYM (el 4 (CONJUNCTS MULT_CLAUSES)); NOT_SUC]), hyp10, hyp11, hyp12;
      SUC ((m + m * n) + n) < SUC ((m + m * p) + p) <=> SUC n < SUC p [sufficient2] by REWRITE_TAC [LT_SUC], sufficient3;
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LT_REFL; LT_0; NOT_SUC], hyp10, hyp11, hyp12, sufficient2;
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8;
|miz}));;

let LT_MULT_RCANCEL = Miz3_inline.prove
 (`!m n p. (m * p) < (n * p) <=> (m < n) /\ ~(p = 0)`,
  ("@binding:arith.ml:611:4:LT_MULT_RCANCEL:0", {miz|forall m n p. m * p < n * p <=> m < n /\ ~(p = 0) by (ONCE_REWRITE_TAC [MULT_SYM; CONJ_SYM] THEN MATCH_ACCEPT_TAC LT_MULT_LCANCEL);
|miz}));;

let LT_MULT2 = Miz3_inline.prove
 (`!m n p q. m < n /\ p < q ==> m * p < n * q`,
  ("@binding:arith.ml:616:4:LT_MULT2:0", {miz|forall m n p q. m < n /\ p < q ==> m * p < n * q
proof
  let m n p q be num;
  assume m < n /\ p < q [hyp];
  exists n'. m * p <= n' /\ n' < n * q [sufficient]
  proof
    take n * p;
    m < n ==> ~(n = 0) [sufficient3] by (CONV_TAC CONTRAPOS_CONV THEN SIMP_TAC [LT]), hyp;
    ~(n = 0) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  qed by ASM_SIMP_TAC [LE_MULT_RCANCEL; LT_IMP_LE; LT_MULT_LCANCEL], hyp, sufficient2;
qed by MATCH_MP_TAC LET_TRANS, sufficient;
|miz}));;

let LE_SQUARE_REFL = Miz3_inline.prove
 (`!n. n <= n * n`,
  ("@binding:arith.ml:623:4:LE_SQUARE_REFL:0", {miz|forall n. n <= n * n
proof
  0 <= 0 * 0 [base] by REWRITE_TAC [MULT_CLAUSES; LE_0; LE_ADDR];
  now [step]
    let n be num;
    thus SUC n <= SUC n * SUC n by REWRITE_TAC [MULT_CLAUSES; LE_0; LE_ADDR];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LT_POW2_REFL = Miz3_inline.prove
 (`!n. n < 2 EXP n`,
  ("@binding:arith.ml:627:4:LT_POW2_REFL:0", {miz|forall n. n < 2 EXP n
proof
  0 < 2 EXP 0 [base]
  proof
    0 < 1 [sufficient] by REWRITE_TAC [ONE; LT];
  qed by REWRITE_TAC [EXP], sufficient;
  now [step]
    let n be num;
    assume n < 2 EXP n [hyp];
    thus SUC n < 2 EXP SUC n
    proof
      n < 2 EXP n /\ SUC 0 <= 2 EXP n [sufficient5] by (ASM_REWRITE_TAC [LE_SUC_LT; TWO] THEN MESON_TAC [EXP_EQ_0; LE_1; NOT_SUC]), hyp;
      n + SUC 0 < 2 EXP n + 2 EXP n [sufficient4] by MATCH_MP_TAC LTE_ADD2, sufficient5;
      n + 1 < 2 EXP n + 2 EXP n [sufficient3] by REWRITE_TAC [ONE; LT], sufficient4;
      SUC n < 2 * 2 EXP n [sufficient2] by REWRITE_TAC [MULT_2; ADD1], sufficient3;
    qed by REWRITE_TAC [EXP], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful "without loss of generality" lemmas.                               *)
(* ------------------------------------------------------------------------- *)

let WLOG_LE = Miz3_inline.prove
 (`(!m n. P m n <=> P n m) /\ (!m n. m <= n ==> P m n) ==> !m n. P m n`,
  ("@binding:arith.ml:638:4:WLOG_LE:0", {miz|parameter P be num->num->bool;
(forall m n. P m n <=> P n m) /\ (forall m n. m <= n ==> P m n)
==> (forall m n. P m n) by MESON_TAC [LE_CASES];
|miz}));;

let WLOG_LT = Miz3_inline.prove
 (`(!m. P m m) /\ (!m n. P m n <=> P n m) /\ (!m n. m < n ==> P m n)
   ==> !m y. P m y`,
  ("@binding:arith.ml:642:4:WLOG_LT:0", {miz|parameter P be num->num->bool;
(forall m. P m m) /\
(forall m n. P m n <=> P n m) /\
(forall m n. m < n ==> P m n)
==> (forall m y. P m y) by MESON_TAC [LT_CASES];
|miz}));;

let WLOG_LE_3 = Miz3_inline.prove
 (`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  ("@binding:arith.ml:647:4:WLOG_LE_3:0", {miz|forall P.
    (forall x y z. P x y z ==> P y x z /\ P x z y) /\
    (forall x y z. x <= y /\ y <= z ==> P x y z)
    ==> (forall x y z. P x y z) by MESON_TAC [LE_CASES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existence of least and greatest elements of (finite) set.                 *)
(* ------------------------------------------------------------------------- *)

let num_WF = Miz3_inline.prove
 (`!P. (!n. (!m. m < n ==> P m) ==> P n) ==> !n. P n`,
  ("@binding:arith.ml:657:4:num_WF:0", {miz|forall P.
    (forall n. (forall m. m < n ==> P m) ==> P n) ==> (forall n. P n)
proof
  let P be num->bool;
  ((\n. forall m. m < n ==> P m) 0 /\
   (forall n.
        (\n. forall m. m < n ==> P m) n
        ==> (\n. forall m. m < n ==> P m) (SUC n))
   ==> (forall n. (\n. forall m. m < n ==> P m) n))
  ==> (forall n. (forall m. m < n ==> P m) ==> P n)
  ==> (forall n. P n) [sufficient] by (REWRITE_TAC [LT; BETA_THM] THEN MESON_TAC [LT]);
qed by MP_TAC (SPEC (parse_term "\\n. !m. m < n ==> P m") num_INDUCTION), sufficient;
|miz}));;

let num_WOP = Miz3_inline.prove
 (`!P. (?n. P n) <=> (?n. P(n) /\ !m. m < n ==> ~P(m))`,
  ("@binding:arith.ml:662:4:num_WOP:0", {miz|forall P.
    (exists n. P n) <=> (exists n. P n /\ (forall m. m < n ==> ~P m))
proof
  let P be num->bool;
  (exists n. P n) ==> (exists n. P n /\ (forall m. m < n ==> ~P m)) [forward]
  proof
    ~(exists n. P n /\ (forall m. m < n ==> ~P m)) ==> ~(exists n. P n) [sufficient]
    proof
      (forall n. ~(P n /\ (forall m. m < n ==> ~P m))) ==> (forall n. ~P n) [sufficient2]
      proof
        assume forall n. ~(P n /\ (forall m. m < n ==> ~P m)) [hyp];
        forall n. (forall m. m < n ==> ~P m) ==> ~P n [sufficient3] by ASM_MESON_TAC [], hyp;
      qed by MATCH_MP_TAC num_WF, sufficient3;
    qed by REWRITE_TAC [NOT_EXISTS_THM], sufficient2;
  qed by CONV_TAC CONTRAPOS_CONV, sufficient;
  (exists n. P n /\ (forall m. m < n ==> ~P m)) ==> (exists n. P n) [backward] by MESON_TAC [];
qed by EQ_TAC, forward, backward;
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
        ==> (?(m:num).
                 (P:num->bool) (m:num) /\
                 (!(x:num).
                      (P:num->bool) (x:num) ==> (x:num) <= (m:num))) [4]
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
                     (P:num->bool) (x:num) ==> (x:num) <= (m':num)))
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
   ("@binding:arith.ml:690:4:LE_INDUCT:0", {miz|forall P.
    (forall m. P m m) /\ (forall m n. m <= n /\ P m n ==> P m (SUC n))
    ==> (forall m n. m <= n ==> P m n)
proof
  let P be num->num->bool;
  (forall m. P m m)
  ==> (forall m d. P m (m + d) ==> P m (SUC (m + d)))
  ==> (forall m d. P m (m + d)) [sufficient]
  proof
    assume forall m. P m m [hyp];
    assume forall m d. P m (m + d) ==> P m (SUC (m + d)) [hyp2];
    let m be num;
    P m (m + 0) [base] by ASM_SIMP_TAC [ADD_CLAUSES], hyp;
    now [step]
      let d be num;
      assume P m (m + d) [hyp3];
      thus P m (m + SUC d) by ASM_SIMP_TAC [ADD_CLAUSES], hyp2, hyp3;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC
  [IMP_CONJ;
  MESON [LE_EXISTS]
    (parse_term "(!m n:num. m <= n ==> R m n) <=> (!m d. R m (m + d))")], sufficient;
|miz}));;

let num_INDUCTION_DOWN = Miz3_inline.prove
 (`!(P:num->bool) m.
        (!n. m <= n ==> P n) /\
        (!n. n < m /\ P(n + 1) ==> P n)
        ==> !n. P n`,
  ("@binding:arith.ml:699:4:num_INDUCTION_DOWN:0", {miz|forall P m.
    (forall n. m <= n ==> P n) /\
    (forall n. n < m /\ P (n + 1) ==> P n)
    ==> (forall n. P n)
proof
  forall P m.
      (forall n. m <= n ==> P n) /\
      (forall n. n < m /\ P (SUC n) ==> P n)
      ==> (forall n. P n) [sufficient]
  proof
    let P be num->bool;
    let m be num;
    assume (forall n. m <= n ==> P n) /\ (forall n. n < m /\ P (SUC n) ==> P n) [hyp];
    (exists M. forall n. ~(n <= M) ==> P n) /\
    ~(exists m. ~P m /\ (forall n. ~(n <= m) ==> P n)) [sufficient5] by (REWRITE_TAC
      [NOT_EXISTS_THM; TAUT (parse_term "~(~p /\\ q) <=> q ==> p"); NOT_LE] THEN ASM_MESON_TAC [LTE_CASES; LT; LT_IMP_LE]), hyp;
    (exists M. forall n. ~P n ==> n <= M) /\
    ~(exists m. ~P m /\ (forall n. ~P n ==> n <= m)) [sufficient4] by ONCE_REWRITE_TAC [TAUT (parse_term "~p ==> q <=> ~q ==> p")], sufficient5;
    ((exists n. ~P n) /\ (exists M. forall n. ~P n ==> n <= M) <=>
     (exists m. ~P m /\ (forall n. ~P n ==> n <= m)))
    ==> ~(exists n. ~P n) [sufficient3] by MATCH_MP_TAC (TAUT (parse_term "q /\\ ~r ==> (p /\\ q <=> r) ==> ~p")), sufficient4;
    ~(exists n. ~P n) [sufficient2] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand lhand) num_MAX)) rand) snd), hyp, sufficient3;
  qed by ONCE_REWRITE_TAC [MESON [] (parse_term "(!x. P x) <=> ~(?x. ~P x)")], sufficient2;
qed by REWRITE_TAC [GSYM ADD1], sufficient;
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
  ("@binding:arith.ml:724:4:NOT_EVEN:0", {miz|forall n. ~EVEN n <=> ODD n
proof
  ~EVEN 0 <=> ODD 0 [base] by ASM_REWRITE_TAC [EVEN; ODD];
  now [step]
    let n be num;
    assume ~EVEN n <=> ODD n [hyp];
    thus ~EVEN (SUC n) <=> ODD (SUC n) by ASM_REWRITE_TAC [EVEN; ODD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let NOT_ODD = Miz3_inline.prove
 (`!n. ~(ODD n) <=> EVEN n`,
  ("@binding:arith.ml:728:4:NOT_ODD:0", {miz|forall n. ~ODD n <=> EVEN n
proof
  ~ODD 0 <=> EVEN 0 [base] by ASM_REWRITE_TAC [EVEN; ODD];
  now [step]
    let n be num;
    assume ~ODD n <=> EVEN n [hyp];
    thus ~ODD (SUC n) <=> EVEN (SUC n) by ASM_REWRITE_TAC [EVEN; ODD], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EVEN_OR_ODD = Miz3_inline.prove
 (`!n. EVEN n \/ ODD n`,
  ("@binding:arith.ml:732:4:EVEN_OR_ODD:0", {miz|forall n. EVEN n \/ ODD n
proof
  EVEN 0 \/ ODD 0 [base] by REWRITE_TAC [EVEN; ODD; NOT_EVEN; NOT_ODD];
  now [step]
    let n be num;
    assume EVEN n \/ ODD n [hyp];
    thus EVEN (SUC n) \/ ODD (SUC n)
    proof
      ODD n \/ EVEN n [sufficient] by (ONCE_REWRITE_TAC [DISJ_SYM] THEN ASM_REWRITE_TAC []), hyp;
    qed by REWRITE_TAC [EVEN; ODD; NOT_EVEN; NOT_ODD], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EVEN_AND_ODD = Miz3_inline.prove
 (`!n. ~(EVEN n /\ ODD n)`,
  ("@binding:arith.ml:737:4:EVEN_AND_ODD:0", {miz|forall n. ~(EVEN n /\ ODD n) by REWRITE_TAC [GSYM NOT_EVEN; ITAUT (parse_term "~(p /\\ ~p)")];
|miz}));;

let EVEN_ADD = Miz3_inline.prove
 (`!m n. EVEN(m + n) <=> (EVEN m <=> EVEN n)`,
  ("@binding:arith.ml:741:4:EVEN_ADD:0", {miz|forall m n. EVEN (m + n) <=> EVEN m <=> EVEN n
proof
  forall n. EVEN (0 + n) <=> EVEN 0 <=> EVEN n [base] by ASM_REWRITE_TAC [EVEN; ADD_CLAUSES];
  now [step]
    let m be num;
    assume forall n. EVEN (m + n) <=> EVEN m <=> EVEN n [hyp];
    thus forall n. EVEN (SUC m + n) <=> EVEN (SUC m) <=> EVEN n
    proof
      forall n. ~(EVEN m <=> EVEN n) <=> ~EVEN m <=> EVEN n [sufficient]
      proof
        now [sufficient2]
          let p be num;
          thus ~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p
          proof
            now [first]
              let n be num;
              thus EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p)
              proof
                EVEN p ==> EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [first2]
                proof
                  assume EVEN p [hyp2];
                qed by ASM_REWRITE_TAC [], hyp2;
                ODD p ==> EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [second]
                proof
                  ~EVEN p ==> EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [sufficient3]
                  proof
                    assume ~EVEN p [hyp3];
                  qed by ASM_REWRITE_TAC [], hyp3;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient3;
              qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD), hyp, first2, second;
            end;
            now [second2]
              let n be num;
              thus ODD n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p)
              proof
                EVEN p ==> ODD n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [first3]
                proof
                  EVEN p ==> ~EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [sufficient4]
                  proof
                    assume EVEN p [hyp4];
                  qed by ASM_REWRITE_TAC [], hyp4;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient4;
                ODD p ==> ODD n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [second3]
                proof
                  ~EVEN p ==> ~EVEN n ==> (~(EVEN m <=> EVEN p) <=> ~EVEN m <=> EVEN p) [sufficient5]
                  proof
                    assume ~EVEN p [hyp5];
                  qed by ASM_REWRITE_TAC [], hyp5;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient5;
              qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD), hyp, first3, second3;
            end;
          qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD), hyp, first, second2;
        end;
      qed by X_GEN_TAC (parse_term "p:num"), hyp, sufficient2;
    qed by ASM_REWRITE_TAC [EVEN; ADD_CLAUSES], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EVEN_MULT = Miz3_inline.prove
 (`!m n. EVEN(m * n) <=> EVEN(m) \/ EVEN(n)`,
  ("@binding:arith.ml:750:4:EVEN_MULT:0", {miz|forall m n. EVEN (m * n) <=> EVEN m \/ EVEN n
proof
  forall n. EVEN (0 * n) <=> EVEN 0 \/ EVEN n [base] by ASM_REWRITE_TAC [MULT_CLAUSES; EVEN_ADD; EVEN];
  now [step]
    let m be num;
    assume forall n. EVEN (m * n) <=> EVEN m \/ EVEN n [hyp];
    thus forall n. EVEN (SUC m * n) <=> EVEN (SUC m) \/ EVEN n
    proof
      forall n. (EVEN m \/ EVEN n <=> EVEN n) <=> ~EVEN m \/ EVEN n [sufficient]
      proof
        now [sufficient2]
          let p be num;
          thus (EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p
          proof
            now [first]
              let n be num;
              thus EVEN n ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p)
              proof
                EVEN p
                ==> EVEN n
                ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [first2]
                proof
                  assume EVEN p [hyp2];
                qed by ASM_REWRITE_TAC [], hyp2;
                ODD p
                ==> EVEN n
                ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [second]
                proof
                  ~EVEN p
                  ==> EVEN n
                  ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [sufficient3]
                  proof
                    assume ~EVEN p [hyp3];
                  qed by ASM_REWRITE_TAC [], hyp3;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient3;
              qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD), hyp, first2, second;
            end;
            now [second2]
              let n be num;
              thus ODD n ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p)
              proof
                EVEN p
                ==> ODD n
                ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [first3]
                proof
                  EVEN p
                  ==> ~EVEN n
                  ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [sufficient4]
                  proof
                    assume EVEN p [hyp4];
                  qed by ASM_REWRITE_TAC [], hyp4;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient4;
                ODD p
                ==> ODD n
                ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [second3]
                proof
                  ~EVEN p
                  ==> ~EVEN n
                  ==> ((EVEN m \/ EVEN p <=> EVEN p) <=> ~EVEN m \/ EVEN p) [sufficient5]
                  proof
                    assume ~EVEN p [hyp5];
                  qed by ASM_REWRITE_TAC [], hyp5;
                qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient5;
              qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "p:num") EVEN_OR_ODD), hyp, first3, second3;
            end;
          qed by DISJ_CASES_THEN MP_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD), hyp, first, second2;
        end;
      qed by X_GEN_TAC (parse_term "p:num"), hyp, sufficient2;
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; EVEN_ADD; EVEN], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EVEN_EXP = Miz3_inline.prove
 (`!m n. EVEN(m EXP n) <=> EVEN(m) /\ ~(n = 0)`,
  ("@binding:arith.ml:759:4:EVEN_EXP:0", {miz|forall m n. EVEN (m EXP n) <=> EVEN m /\ ~(n = 0)
proof
  let m be num;
  EVEN (m EXP 0) <=> EVEN m /\ ~(0 = 0) [base] by ASM_REWRITE_TAC [EVEN; EXP; ONE; EVEN_MULT; NOT_SUC];
  now [step]
    let n be num;
    assume EVEN (m EXP n) <=> EVEN m /\ ~(n = 0) [hyp];
    thus EVEN (m EXP SUC n) <=> EVEN m /\ ~(SUC n = 0) by (ASM_REWRITE_TAC [EVEN; EXP; ONE; EVEN_MULT; NOT_SUC] THEN CONV_TAC ITAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ODD_ADD = Miz3_inline.prove
 (`!m n. ODD(m + n) <=> ~(ODD m <=> ODD n)`,
  ("@binding:arith.ml:765:4:ODD_ADD:0", {miz|forall m n. ODD (m + n) <=> ~(ODD m <=> ODD n)
proof
  let m n be num;
qed by (REWRITE_TAC [GSYM NOT_EVEN; EVEN_ADD] THEN CONV_TAC ITAUT);
|miz}));;

let ODD_MULT = Miz3_inline.prove
 (`!m n. ODD(m * n) <=> ODD(m) /\ ODD(n)`,
  ("@binding:arith.ml:770:4:ODD_MULT:0", {miz|forall m n. ODD (m * n) <=> ODD m /\ ODD n
proof
  let m n be num;
qed by (REWRITE_TAC [GSYM NOT_EVEN; EVEN_MULT] THEN CONV_TAC ITAUT);
|miz}));;

let ODD_EXP = Miz3_inline.prove
 (`!m n. ODD(m EXP n) <=> ODD(m) \/ (n = 0)`,
  ("@binding:arith.ml:775:4:ODD_EXP:0", {miz|forall m n. ODD (m EXP n) <=> ODD m \/ n = 0
proof
  let m be num;
  ODD (m EXP 0) <=> ODD m \/ 0 = 0 [base] by ASM_REWRITE_TAC [ODD; EXP; ONE; ODD_MULT; NOT_SUC];
  now [step]
    let n be num;
    assume ODD (m EXP n) <=> ODD m \/ n = 0 [hyp];
    thus ODD (m EXP SUC n) <=> ODD m \/ SUC n = 0 by (ASM_REWRITE_TAC [ODD; EXP; ONE; ODD_MULT; NOT_SUC] THEN CONV_TAC ITAUT), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EVEN_DOUBLE = Miz3_inline.prove
 (`!n. EVEN(2 * n)`,
  ("@binding:arith.ml:781:4:EVEN_DOUBLE:0", {miz|forall n. EVEN (2 * n)
proof
  let n be num;
  EVEN 2 [sufficient2] by (PURE_REWRITE_TAC [BIT0_THM; BIT1_THM] THEN REWRITE_TAC [EVEN; EVEN_ADD]);
  EVEN 2 \/ EVEN n [sufficient] by DISJ1_TAC, sufficient2;
qed by REWRITE_TAC [EVEN_MULT], sufficient;
|miz}));;

let ODD_DOUBLE = Miz3_inline.prove
 (`!n. ODD(SUC(2 * n))`,
  ("@binding:arith.ml:786:4:ODD_DOUBLE:0", {miz|forall n. ODD (SUC (2 * n)) by (REWRITE_TAC [ODD] THEN REWRITE_TAC [NOT_ODD; EVEN_DOUBLE]);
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
          ==> (?(m:num). (SUC:num->num) (n:num) = 2 * (m:num)) [10]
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
          ==> (?(m:num).
                   (SUC:num->num) (n:num) =
                   (SUC:num->num) (2 * (m:num))) [16]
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
    qed from REWRITE_TAC [EVEN_DOUBLE];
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
    qed from REWRITE_TAC [ODD_DOUBLE];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (CHOOSE_THEN SUBST1_TAC)),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
|miz}));;

let EVEN_ODD_DECOMPOSITION = Miz3_inline.prove
 (`!n. (?k m. ODD m /\ (n = 2 EXP k * m)) <=> ~(n = 0)`,
  ("@binding:arith.ml:814:4:EVEN_ODD_DECOMPOSITION:0", {miz|forall n. (exists k m. ODD m /\ n = 2 EXP k * m) <=> ~(n = 0)
proof
  forall n.
      (forall m.
           m < n
           ==> ((exists k m'. ODD m' /\ m = 2 EXP k * m') <=> ~(m = 0)))
      ==> ((exists k m. ODD m /\ n = 2 EXP k * m) <=> ~(n = 0)) [sufficient]
  proof
    let n be num;
    assume forall m.
        m < n ==> ((exists k m'. ODD m' /\ m = 2 EXP k * m') <=> ~(m = 0)) [hyp];
    now [first]
      assume EVEN n [hyp2];
      thus (exists k m. ODD m /\ n = 2 EXP k * m) <=> ~(n = 0)
      proof
        (exists m. n = 2 * m)
        ==> ((exists k m. ODD m /\ n = 2 EXP k * m) <=> ~(n = 0)) [sufficient2]
        proof
          now [sufficient3]
            let m be num;
            assume forall m'.
                m' < 2 * m
                ==> ((exists k m''. ODD m'' /\ m' = 2 EXP k * m'') <=> ~(m' = 0)) [hyp3];
            thus (exists k m'. ODD m' /\ 2 * m = 2 EXP k * m') <=> ~(2 * m = 0)
            proof
              (m < 2 * m
               ==> ((exists k m''. ODD m'' /\ m = 2 EXP k * m'') <=> ~(m = 0)))
              ==> ((exists k m'. ODD m' /\ 2 * m = 2 EXP k * m') <=> ~(2 * m = 0)) [sufficient4]
              proof
                cases;
                suppose m = 0 [case_hyp];
                  ~(exists k m'. ODD m' /\ 2 EXP k * m' = 0) [sufficient7] by (REWRITE_TAC [EXP_EQ_0; MULT_EQ_0; TWO; NOT_SUC] THEN MESON_TAC [ODD]), case_hyp;
                  ~(exists k m'. ODD m' /\ 0 = 2 EXP k * m') [sufficient6] by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), case_hyp, sufficient7;
                  (0 < 2 * 0 ==> ~(exists k m''. ODD m'' /\ 0 = 2 EXP k * m''))
                  ==> ~(exists k m'. ODD m' /\ 2 * 0 = 2 EXP k * m') [sufficient5] by REWRITE_TAC [MULT_CLAUSES; LT], sufficient6;
                qed by ASM_REWRITE_TAC [MULT_EQ_0], case_hyp, sufficient5;
                suppose ~(m = 0) [case_hyp2];
                  (m < 2 * m ==> (exists k m''. ODD m'' /\ m = 2 EXP k * m''))
                  ==> ((exists k m'. ODD m' /\ 2 * m = 2 EXP k * m') <=> ~(2 = 0)) [sufficient8]
                  proof
                    m < 2 * m [first2] by (GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))] THEN ASM_REWRITE_TAC [LT_MULT_RCANCEL; TWO; LT]), case_hyp2;
                    (exists k m''. ODD m'' /\ m = 2 EXP k * m'')
                    ==> ((exists k m'. ODD m' /\ 2 * m = 2 EXP k * m') <=> ~(2 = 0)) [second]
                    proof
                      (exists k m''. ODD m'' /\ m = SUC 1 EXP k * m'')
                      ==> (exists k m'. ODD m' /\ SUC 1 * m = SUC 1 EXP k * m') [sufficient9]
                      proof
                        (exists k m''. ODD m'' /\ m = 2 EXP k * m'')
                        ==> (exists k m'. ODD m' /\ 2 * m = 2 EXP k * m') [sufficient10]
                        proof
                          (exists m'' k. ODD m'' /\ m = 2 EXP k * m'')
                          ==> (exists m' k. ODD m' /\ 2 * m = 2 EXP k * m') [sufficient11]
                          proof
                            forall m''.
                                (exists k. ODD m'' /\ m = 2 EXP k * m'')
                                ==> (exists k. ODD m'' /\ 2 * m = 2 EXP k * m'') [sufficient12]
                            proof
                              now [sufficient13]
                                let p be num;
                                thus (exists k. ODD p /\ m = 2 EXP k * p)
                                ==> (exists k. ODD p /\ 2 * m = 2 EXP k * p)
                                proof
                                  now [sufficient14]
                                    let k be num;
                                    assume ODD p [hyp4];
                                    assume m = 2 EXP k * p [hyp5];
                                    thus exists k. ODD p /\ 2 * m = 2 EXP k * p
                                    proof
                                      take SUC k;
                                    qed by ASM_REWRITE_TAC [EXP; MULT_ASSOC], hyp4, hyp5;
                                  end;
                                qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC), case_hyp2, sufficient14;
                              end;
                            qed by X_GEN_TAC (parse_term "p:num"), case_hyp2, sufficient13;
                          qed by MATCH_MP_TAC MONO_EXISTS, sufficient12;
                        qed by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient11;
                      qed by REWRITE_TAC [GSYM TWO], sufficient10;
                    qed by REWRITE_TAC [TWO; NOT_SUC], sufficient9;
                  qed by ANTS_TAC, case_hyp2, first2, second;
                qed by ASM_REWRITE_TAC [MULT_EQ_0], case_hyp2, sufficient8;
              end;
            qed by FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num"))), hyp3, sufficient4;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC), hyp, sufficient3;
      qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS])), hyp, hyp2, sufficient2;
    end;
    now [second2]
      assume ODD n [hyp6];
      thus (exists k m. ODD m /\ n = 2 EXP k * m) <=> ~(n = 0) by ASM_MESON_TAC [ODD; EXP; MULT_CLAUSES], hyp, hyp6;
    end;
  qed by DISJ_CASES_TAC (SPEC (parse_term "n:num") EVEN_OR_ODD), hyp, first, second2;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cutoff subtraction, also defined recursively. (Not the HOL88 defn.)       *)
(* ------------------------------------------------------------------------- *)

let SUB = new_recursive_definition num_RECURSION
 `(!m. m - 0 = m) /\
  (!m n. m - (SUC n) = PRE(m - n))`;;

let SUB_0 = Miz3_inline.prove
 (`!m. (0 - m = 0) /\ (m - 0 = m)`,
  ("@binding:arith.ml:845:4:SUB_0:0", {miz|forall m. 0 - m = 0 /\ m - 0 = m
proof
  forall m. 0 - m = 0 [sufficient]
  proof
    0 - 0 = 0 [base] by ASM_REWRITE_TAC [SUB; PRE];
    now [step]
      let m be num;
      assume 0 - m = 0 [hyp];
      thus 0 - SUC m = 0 by ASM_REWRITE_TAC [SUB; PRE], hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [SUB], sufficient;
|miz}));;

let SUB_PRESUC = Miz3_inline.prove
 (`!m n. PRE(SUC m - n) = m - n`,
  ("@binding:arith.ml:849:4:SUB_PRESUC:0", {miz|forall m n. PRE (SUC m - n) = m - n
proof
  let m be num;
  PRE (SUC m - 0) = m - 0 [base] by ASM_REWRITE_TAC [SUB; PRE];
  now [step]
    let n be num;
    assume PRE (SUC m - n) = m - n [hyp];
    thus PRE (SUC m - SUC n) = m - SUC n by ASM_REWRITE_TAC [SUB; PRE], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUB_SUC = Miz3_inline.prove
 (`!m n. SUC m - SUC n = m - n`,
  ("@binding:arith.ml:853:4:SUB_SUC:0", {miz|forall m n. SUC m - SUC n = m - n
proof
  SUC 0 - SUC 0 = 0 - 0 [branch] by ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC];
  now [branch2]
    let n be num;
    thus SUC 0 - SUC (SUC n) = 0 - SUC n by ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC];
  end;
  now [branch3]
    let m be num;
    thus SUC (SUC m) - SUC 0 = SUC m - 0 by ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC];
  end;
  now [branch4]
    let m n be num;
    thus SUC (SUC m) - SUC (SUC n) = SUC m - SUC n by ASM_REWRITE_TAC [SUB; PRE; SUB_PRESUC];
  end;
qed by REPEAT INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let SUB_REFL = Miz3_inline.prove
 (`!n. n - n = 0`,
  ("@binding:arith.ml:857:4:SUB_REFL:0", {miz|forall n. n - n = 0
proof
  0 - 0 = 0 [base] by ASM_REWRITE_TAC [SUB_SUC; SUB_0];
  now [step]
    let n be num;
    assume n - n = 0 [hyp];
    thus SUC n - SUC n = 0 by ASM_REWRITE_TAC [SUB_SUC; SUB_0], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_SUB = Miz3_inline.prove
 (`!m n. (m + n) - n = m`,
  ("@binding:arith.ml:861:4:ADD_SUB:0", {miz|forall m n. (m + n) - n = m
proof
  let m be num;
  (m + 0) - 0 = m [base] by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_SUC; SUB_0];
  now [step]
    let n be num;
    assume (m + n) - n = m [hyp];
    thus (m + SUC n) - SUC n = m by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_SUC; SUB_0], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ADD_SUB2 = Miz3_inline.prove
 (`!m n. (m + n) - m = n`,
  ("@binding:arith.ml:865:4:ADD_SUB2:0", {miz|forall m n. (m + n) - m = n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC ADD_SUB);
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
      ==> (!(n:num). ((m:num) - (n:num) = 0) = ((m:num) <= (n:num)))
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
  ("@binding:arith.ml:874:4:ADD_SUBR2:0", {miz|forall m n. m - (m + n) = 0 by REWRITE_TAC [SUB_EQ_0; LE_ADD];
|miz}));;

let ADD_SUBR = Miz3_inline.prove
 (`!m n. n - (m + n) = 0`,
  ("@binding:arith.ml:878:4:ADD_SUBR:0", {miz|forall m n. n - (m + n) = 0 by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC ADD_SUBR2);
|miz}));;

let SUB_ADD = Miz3_inline.prove
 (`!m n. n <= m ==> ((m - n) + n = m)`,
  ("@binding:arith.ml:882:4:SUB_ADD:0", {miz|forall m n. n <= m ==> m - n + n = m
proof
  forall m n. (exists d. m = n + d) ==> m - n + n = m [sufficient]
  proof
    now [sufficient2]
      let d n m be num;
      assume m = n + d [hyp];
      thus m - n + n = m by (ASM_REWRITE_TAC [ONCE_REWRITE_RULE [ADD_SYM] ADD_SUB] THEN MATCH_ACCEPT_TAC ADD_SYM), hyp;
    end;
  qed by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [LE_EXISTS], sufficient;
|miz}));;

let SUB_ADD_LCANCEL = Miz3_inline.prove
 (`!m n p. (m + n) - (m + p) = n - p`,
  ("@binding:arith.ml:888:4:SUB_ADD_LCANCEL:0", {miz|forall m n p. (m + n) - (m + p) = n - p
proof
  forall n p. (0 + n) - (0 + p) = n - p [base] by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_0; SUB_SUC];
  now [step]
    let m be num;
    assume forall n p. (m + n) - (m + p) = n - p [hyp];
    thus forall n p. (SUC m + n) - (SUC m + p) = n - p by ASM_REWRITE_TAC [ADD_CLAUSES; SUB_0; SUB_SUC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUB_ADD_RCANCEL = Miz3_inline.prove
 (`!m n p. (m + p) - (n + p) = m - n`,
  ("@binding:arith.ml:892:4:SUB_ADD_RCANCEL:0", {miz|forall m n p. (m + p) - (n + p) = m - n by (ONCE_REWRITE_TAC [ADD_SYM] THEN MATCH_ACCEPT_TAC SUB_ADD_LCANCEL);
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
          from REWRITE_TAC [ONCE_REWRITE_RULE [ADD_SYM] ADD_SUB];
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
  ("@binding:arith.ml:906:4:RIGHT_SUB_DISTRIB:0", {miz|forall m n p. (m - n) * p = m * p - n * p by (ONCE_REWRITE_TAC [MULT_SYM] THEN MATCH_ACCEPT_TAC LEFT_SUB_DISTRIB);
|miz}));;

let SUC_SUB1 = Miz3_inline.prove
 (`!n. SUC n - 1 = n`,
  ("@binding:arith.ml:910:4:SUC_SUB1:0", {miz|forall n. SUC n - 1 = n by REWRITE_TAC [ONE; SUB_SUC; SUB_0];
|miz}));;

let EVEN_SUB = Miz3_inline.prove
 (`!m n. EVEN(m - n) <=> m <= n \/ (EVEN(m) <=> EVEN(n))`,
  ("@binding:arith.ml:914:4:EVEN_SUB:0", {miz|forall m n. EVEN (m - n) <=> m <= n \/ (EVEN m <=> EVEN n)
proof
  let m n be num;
  cases;
  suppose m <= n [case_hyp];
  qed by ASM_MESON_TAC [SUB_EQ_0; EVEN], case_hyp;
  suppose ~(m <= n) [case_hyp2];
    now [first]
      assume m <= n [hyp];
      thus EVEN (m - n) <=> m <= n \/ (EVEN m <=> EVEN n)
      proof
        EVEN (m - n) <=> EVEN m <=> EVEN n [sufficient] by (FIRST_ASSUM
          ((o) ((o) MP_TAC (AP_TERM (parse_term "EVEN"))) (MATCH_MP SUB_ADD)) THEN ASM_MESON_TAC [EVEN_ADD]), case_hyp2, hyp;
      qed by ASM_SIMP_TAC [], case_hyp2, hyp, sufficient;
    end;
    now [second]
      assume n <= m [hyp2];
      thus EVEN (m - n) <=> m <= n \/ (EVEN m <=> EVEN n)
      proof
        EVEN (m - n) <=> EVEN m <=> EVEN n [sufficient2] by (FIRST_ASSUM
          ((o) ((o) MP_TAC (AP_TERM (parse_term "EVEN"))) (MATCH_MP SUB_ADD)) THEN ASM_MESON_TAC [EVEN_ADD]), case_hyp2, hyp2;
      qed by ASM_SIMP_TAC [], case_hyp2, hyp2, sufficient2;
    end;
  qed by DISJ_CASES_TAC (SPECL [parse_term "m:num"; parse_term "n:num"] LE_CASES), case_hyp2, first, second;
end;
|miz}));;

let ODD_SUB = Miz3_inline.prove
 (`!m n. ODD(m - n) <=> n < m /\ ~(ODD m <=> ODD n)`,
  ("@binding:arith.ml:922:4:ODD_SUB:0", {miz|forall m n. ODD (m - n) <=> n < m /\ ~(ODD m <=> ODD n) by (REWRITE_TAC [GSYM NOT_EVEN; EVEN_SUB; DE_MORGAN_THM; NOT_LE] THEN CONV_TAC TAUT);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The factorial function.                                                   *)
(* ------------------------------------------------------------------------- *)

let FACT = new_recursive_definition num_RECURSION
  `(FACT 0 = 1) /\
   (!n. FACT (SUC n) = (SUC n) * FACT(n))`;;

let FACT_LT = Miz3_inline.prove
 (`!n. 0 < FACT n`,
  ("@binding:arith.ml:935:4:FACT_LT:0", {miz|forall n. 0 < FACT n
proof
  0 < FACT 0 [base] by (ASM_REWRITE_TAC [FACT; LT_MULT] THEN REWRITE_TAC [ONE; LT_0]);
  now [step]
    let n be num;
    assume 0 < FACT n [hyp];
    thus 0 < FACT (SUC n) by (ASM_REWRITE_TAC [FACT; LT_MULT] THEN REWRITE_TAC [ONE; LT_0]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FACT_LE = Miz3_inline.prove
 (`!n. 1 <= FACT n`,
  ("@binding:arith.ml:940:4:FACT_LE:0", {miz|forall n. 1 <= FACT n by REWRITE_TAC [ONE; LE_SUC_LT; FACT_LT];
|miz}));;

let FACT_NZ = Miz3_inline.prove
 (`!n. ~(FACT n = 0)`,
  ("@binding:arith.ml:944:4:FACT_NZ:0", {miz|forall n. ~(FACT n = 0) by REWRITE_TAC [GSYM LT_NZ; FACT_LT];
|miz}));;

let FACT_MONO = Miz3_inline.prove
 (`!m n. m <= n ==> FACT m <= FACT n`,
  ("@binding:arith.ml:948:4:FACT_MONO:0", {miz|forall m n. m <= n ==> FACT m <= FACT n
proof
  let m n be num;
  now [sufficient]
    let d be num;
    thus FACT m <= FACT (m + d)
    proof
      forall d. FACT m <= FACT (m + d) [sufficient2]
      proof
        FACT m <= FACT (m + 0) [base] by REWRITE_TAC [ADD_CLAUSES; LE_REFL];
        now [step]
          let d be num;
          assume FACT m <= FACT (m + d) [hyp];
          thus FACT m <= FACT (m + SUC d)
          proof
            FACT m <= FACT (SUC (m + d)) [sufficient3]
            proof
              FACT m <= SUC (m + d) * FACT (m + d) [sufficient4]
              proof
                exists n. FACT m <= n /\ n <= SUC (m + d) * FACT (m + d) [sufficient5]
                proof
                  take FACT (m + d);
                  1 * FACT (m + d) <= SUC (m + d) * FACT (m + d) [sufficient7] by (REWRITE_TAC [LE_MULT_RCANCEL] THEN REWRITE_TAC [ONE; LE_SUC; LE_0]), hyp;
                  FACT (m + d) <= SUC (m + d) * FACT (m + d) [sufficient6] by GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))], hyp, sufficient7;
                qed by ASM_REWRITE_TAC [], hyp, sufficient6;
              qed by MATCH_MP_TAC LE_TRANS, sufficient5;
            qed by REWRITE_TAC [FACT], sufficient4;
          qed by REWRITE_TAC [ADD_CLAUSES; LE_REFL], sufficient3;
        end;
      qed by INDUCT_TAC, base, step;
    qed by SPEC_TAC ((parse_term "d:num"), (parse_term "d:num")), sufficient2;
  end;
qed by DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS])), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More complicated theorems about exponential.                              *)
(* ------------------------------------------------------------------------- *)

let EXP_LT_0 = Miz3_inline.prove
 (`!n x. 0 < x EXP n <=> ~(x = 0) \/ (n = 0)`,
  ("@binding:arith.ml:965:4:EXP_LT_0:0", {miz|forall n x. 0 < x EXP n <=> ~(x = 0) \/ n = 0 by REWRITE_TAC [GSYM NOT_LE; LE; EXP_EQ_0; DE_MORGAN_THM];
|miz}));;

let LT_EXP = Miz3_inline.prove
 (`!x m n. x EXP m < x EXP n <=> 2 <= x /\ m < n \/
                                 (x = 0) /\ ~(m = 0) /\ (n = 0)`,
  ("@binding:arith.ml:969:4:LT_EXP:0", {miz|forall x m n.
    x EXP m < x EXP n <=> 2 <= x /\ m < n \/ x = 0 /\ ~(m = 0) /\ n = 0
proof
  let x m n be num;
  cases;
  suppose x = 0 [case_hyp];
    0 EXP m < 0 EXP n <=> 2 <= 0 /\ m < n \/ ~(m = 0) /\ n = 0 [sufficient]
    proof
      0 EXP m < 0 EXP n <=> ~(m = 0) /\ n = 0 [sufficient2]
      proof
        forall n. 0 EXP m < 0 EXP n <=> ~(m = 0) /\ n = 0 [sufficient3]
        proof
          0 EXP m < 0 EXP 0 <=> ~(m = 0) /\ 0 = 0 [base]
          proof
            0 EXP m < 1 <=> ~(m = 0) [sufficient4]
            proof
              forall m. 0 EXP m < 1 <=> ~(m = 0) [sufficient5]
              proof
                0 EXP 0 < 1 <=> ~(0 = 0) [base2] by REWRITE_TAC [EXP; MULT_CLAUSES; NOT_SUC; LT_REFL; LT];
                now [step]
                  let m be num;
                  assume 0 EXP m < 1 <=> ~(m = 0) [hyp];
                  thus 0 EXP SUC m < 1 <=> ~(SUC m = 0) by (REWRITE_TAC [EXP; MULT_CLAUSES; NOT_SUC; LT_REFL; LT] THEN REWRITE_TAC [ONE; LT_0]), case_hyp, hyp;
                end;
              qed by INDUCT_TAC, base2, step;
            qed by SPEC_TAC ((parse_term "m:num"), (parse_term "m:num")), case_hyp, sufficient5;
          qed by REWRITE_TAC [EXP; NOT_SUC; MULT_CLAUSES; LT], sufficient4;
          now [step2]
            let n be num;
            thus 0 EXP m < 0 EXP SUC n <=> ~(m = 0) /\ SUC n = 0 by REWRITE_TAC [EXP; NOT_SUC; MULT_CLAUSES; LT];
          end;
        qed by INDUCT_TAC, base, step2;
      qed by SPEC_TAC ((parse_term "n:num"), (parse_term "n:num")), case_hyp, sufficient3;
    qed by REWRITE_TAC [GSYM NOT_LT; TWO; ONE; LT], sufficient2;
  qed by ASM_REWRITE_TAC [], case_hyp, sufficient;
  suppose ~(x = 0) [case_hyp2];
    x EXP m < x EXP n <=> 2 <= x /\ m < n [sufficient6]
    proof
      x EXP m < x EXP n ==> 2 <= x /\ m < n [forward]
      proof
        ~(2 <= x /\ m < n) ==> ~(x EXP m < x EXP n) [sufficient7]
        proof
          x < 2 \/ n <= m ==> x EXP n <= x EXP m [sufficient8]
          proof
            (x = SUC 0 \/ x = 0) \/ n <= m ==> x EXP n <= x EXP m [sufficient9]
            proof
              x = 1 \/ n <= m ==> x EXP n <= x EXP m [sufficient10]
              proof
                now [first]
                  assume x = 1 [hyp3];
                  thus x EXP n <= x EXP m by ASM_REWRITE_TAC [EXP_ONE; LE_REFL], hyp3;
                end;
                now [second]
                  assume n <= m [hyp4];
                  thus x EXP n <= x EXP m
                  proof
                    now [sufficient11]
                      let d be num;
                      thus x EXP n <= x EXP (n + d)
                      proof
                        forall d. x EXP n <= x EXP (n + d) [sufficient12]
                        proof
                          x EXP n <= x EXP (n + 0) [base3] by REWRITE_TAC [ADD_CLAUSES; EXP; LE_REFL];
                          now [step3]
                            let d be num;
                            assume x EXP n <= x EXP (n + d) [hyp5];
                            thus x EXP n <= x EXP (n + SUC d)
                            proof
                              x EXP n <= x * x EXP (n + d) [sufficient13]
                              proof
                                exists n'. x EXP n <= n' /\ n' <= x * x EXP (n + d) [sufficient14]
                                proof
                                  take 1 * x EXP (n + d);
                                  thus x EXP n <= 1 * x EXP (n + d) by ASM_REWRITE_TAC [MULT_CLAUSES], hyp5;
                                  thus 1 * x EXP (n + d) <= x * x EXP (n + d)
                                  proof
                                    ~(1 <= x) ==> ~ ~(x = 0) [sufficient18] by (REWRITE_TAC [NOT_LE] THEN REWRITE_TAC [ONE; LT]), hyp4, hyp5;
                                    ~(x = 0) ==> 1 <= x [sufficient17] by CONV_TAC CONTRAPOS_CONV, hyp4, hyp5, sufficient18;
                                    1 <= x [sufficient16] by MATCH_MP_TAC, sufficient17, case_hyp2;
                                    1 <= x \/ x EXP (n + d) = 0 [sufficient15] by DISJ1_TAC, case_hyp2, hyp4, hyp5, sufficient16;
                                  qed by REWRITE_TAC [LE_MULT_RCANCEL], sufficient15;
                                end;
                              qed by MATCH_MP_TAC LE_TRANS, sufficient14;
                            qed by REWRITE_TAC [ADD_CLAUSES; EXP; LE_REFL], sufficient13;
                          end;
                        qed by INDUCT_TAC, base3, step3;
                      qed by SPEC_TAC ((parse_term "d:num"), (parse_term "d:num")), case_hyp2, hyp4, sufficient12;
                    end;
                  qed by FIRST_ASSUM
                    ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
                       (REWRITE_RULE [LE_EXISTS])), case_hyp2, hyp4, sufficient11;
                end;
              qed by STRIP_TAC, case_hyp2, first, second;
            qed by ASM_REWRITE_TAC [SYM ONE], case_hyp2, sufficient10;
          qed by REWRITE_TAC [TWO; ONE; LT], sufficient9;
        qed by REWRITE_TAC [NOT_LT; DE_MORGAN_THM; NOT_LE], sufficient8;
      qed by CONV_TAC CONTRAPOS_CONV, case_hyp2, sufficient7;
      now [backward]
        assume 2 <= x /\ m < n [hyp6];
        2 <= x [part] by MESON_TAC, hyp6;
        m < n [part2] by MESON_TAC, hyp6;
        thus x EXP m < x EXP n
        proof
          now [sufficient19]
            let d be num;
            thus x EXP m < x EXP (m + SUC d)
            proof
              forall d. x EXP m < x EXP (m + SUC d) [sufficient20]
              proof
                x EXP m < x EXP (m + SUC 0) [base4]
                proof
                  x EXP m < x * x EXP m [sufficient21]
                  proof
                    exists n. x EXP m < n /\ n <= x * x EXP m [sufficient22]
                    proof
                      take 2 * x EXP m;
                      thus x EXP m < 2 * x EXP m by ASM_REWRITE_TAC [MULT_2; LT_ADD; EXP_LT_0], case_hyp2;
                      thus 2 * x EXP m <= x * x EXP m by ASM_REWRITE_TAC [LE_MULT_RCANCEL], part;
                    end;
                  qed by MATCH_MP_TAC LTE_TRANS, sufficient22;
                qed by REWRITE_TAC [ADD_CLAUSES; EXP], sufficient21;
                now [step4]
                  let d be num;
                  assume x EXP m < x EXP (m + SUC d) [hyp7];
                  thus x EXP m < x EXP (m + SUC (SUC d))
                  proof
                    x EXP m < x * x * x EXP (m + d) [sufficient23]
                    proof
                      exists n. x EXP m < n /\ n <= x * x * x EXP (m + d) [sufficient24]
                      proof
                        take x EXP (m + SUC d);
                        x EXP (m + SUC d) <= x * x * x EXP (m + d) [sufficient25]
                        proof
                          x <= x * x \/ x EXP (m + d) = 0 [sufficient26]
                          proof
                            x <= x * x [sufficient27]
                            proof
                              exists n. x <= n /\ n <= x * x [sufficient28]
                              proof
                                take x * 1;
                                thus x <= x * 1 by REWRITE_TAC [MULT_CLAUSES; LE_REFL];
                                thus x * 1 <= x * x
                                proof
                                  ~(1 <= x) ==> ~ ~(x = 0) [sufficient32] by (REWRITE_TAC [NOT_LE] THEN REWRITE_TAC [ONE; LT]), part, part2, hyp7;
                                  ~(x = 0) ==> 1 <= x [sufficient31] by CONV_TAC CONTRAPOS_CONV, part, part2, hyp7, sufficient32;
                                  1 <= x [sufficient30] by MATCH_MP_TAC, sufficient31, case_hyp2;
                                  x = 0 \/ 1 <= x [sufficient29] by DISJ2_TAC, case_hyp2, part, part2, hyp7, sufficient30;
                                qed by REWRITE_TAC [LE_MULT_LCANCEL], sufficient29;
                              end;
                            qed by MATCH_MP_TAC LE_TRANS, sufficient28;
                          qed by DISJ1_TAC, case_hyp2, part, part2, hyp7, sufficient27;
                        qed by REWRITE_TAC [ADD_CLAUSES; EXP; MULT_ASSOC; LE_MULT_RCANCEL], sufficient26;
                      qed by ASM_REWRITE_TAC [], case_hyp2, part, part2, hyp7, sufficient25;
                    qed by MATCH_MP_TAC LTE_TRANS, sufficient24;
                  qed by REWRITE_TAC [ADD_CLAUSES; EXP], sufficient23;
                end;
              qed by INDUCT_TAC, base4, step4;
            qed by SPEC_TAC ((parse_term "d:num"), (parse_term "d:num")), case_hyp2, part, part2, sufficient20;
          end;
        qed by FIRST_ASSUM
          ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
             (REWRITE_RULE [LT_EXISTS])), case_hyp2, part, part2, sufficient19;
      end;
    qed by EQ_TAC, forward, backward;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient6;
end;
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
  ("@binding:arith.ml:1025:4:EQ_EXP:0", {miz|forall x m n.
    x EXP m = x EXP n <=>
    (if x = 0 then m = 0 <=> n = 0 else x = 1 \/ m = n)
proof
  let x m n be num;
  x EXP m <= x EXP n /\ x EXP n <= x EXP m <=>
  (if x = 0 then m = 0 <=> n = 0 else x = 1 \/ m = n) [sufficient]
  proof
    cases;
    suppose x = 0 [case_hyp];
      (m = 0 ==> n = 0) /\ (n = 0 ==> m = 0) <=> m = 0 <=> n = 0 [sufficient2] by (REWRITE_TAC [GSYM LE_ANTISYM] THEN CONV_TAC TAUT), case_hyp;
      x EXP m <= x EXP n /\ x EXP n <= x EXP m <=> m = 0 <=> n = 0 [reduced] by ASM_REWRITE_TAC [LE_EXP], case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(x = 0) [case_hyp2];
      (x = 1 \/ m <= n) /\ (x = 1 \/ n <= m) <=> x = 1 \/ m = n [sufficient3] by (REWRITE_TAC [GSYM LE_ANTISYM] THEN CONV_TAC TAUT), case_hyp2;
      x EXP m <= x EXP n /\ x EXP n <= x EXP m <=> x = 1 \/ m = n [reduced2] by ASM_REWRITE_TAC [LE_EXP], case_hyp2, sufficient3;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM LE_ANTISYM; LE_EXP], sufficient;
|miz}));;

let EXP_MONO_LE_IMP = Miz3_inline.prove
 (`!x y n. x <= y ==> x EXP n <= y EXP n`,
  ("@binding:arith.ml:1033:4:EXP_MONO_LE_IMP:0", {miz|forall x y n. x <= y ==> x EXP n <= y EXP n
proof
  forall x y. x <= y ==> (forall n. x EXP n <= y EXP n) [sufficient]
  proof
    let x y be num;
    assume x <= y [hyp];
    x EXP 0 <= y EXP 0 [base] by ASM_SIMP_TAC [LE_MULT2; EXP; LE_REFL];
    now [step]
      let n be num;
      assume x EXP n <= y EXP n [hyp2];
      thus x EXP SUC n <= y EXP SUC n by ASM_SIMP_TAC [LE_MULT2; EXP; LE_REFL], hyp, hyp2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let EXP_MONO_LT_IMP = Miz3_inline.prove
 (`!x y n. x < y /\ ~(n = 0) ==> x EXP n < y EXP n`,
  ("@binding:arith.ml:1039:4:EXP_MONO_LT_IMP:0", {miz|forall x y n. x < y /\ ~(n = 0) ==> x EXP n < y EXP n
proof
  let x be num;
  let y be num;
  x < y /\ ~(0 = 0) ==> x EXP 0 < y EXP 0 [base] by REWRITE_TAC [NOT_SUC; EXP];
  now [step]
    let n be num;
    assume x < y /\ ~(n = 0) ==> x EXP n < y EXP n [hyp];
    thus x < y /\ ~(SUC n = 0) ==> x EXP SUC n < y EXP SUC n
    proof
      x < y ==> x * x EXP n < y * y EXP n [sufficient]
      proof
        assume x < y [hyp2];
        exists n'. x * x EXP n <= n' /\ n' < y * y EXP n [sufficient2]
        proof
          take x * y EXP n;
        qed by (ASM_SIMP_TAC
          [LT_IMP_LE; LE_MULT_LCANCEL; LT_MULT_RCANCEL; EXP_MONO_LE_IMP; EXP_EQ_0] THEN ASM_MESON_TAC [CONJUNCT1 LT]), hyp, hyp2;
      qed by MATCH_MP_TAC LET_TRANS, sufficient2;
    qed by REWRITE_TAC [NOT_SUC; EXP], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EXP_MONO_LE = Miz3_inline.prove
 (`!x y n. x EXP n <= y EXP n <=> x <= y \/ n = 0`,
  ("@binding:arith.ml:1047:4:EXP_MONO_LE:0", {miz|forall x y n. x EXP n <= y EXP n <=> x <= y \/ n = 0
proof
  let x y n be num;
  now [forward]
    assume x EXP n <= y EXP n [hyp];
    thus x <= y \/ n = 0 by ASM_MESON_TAC [NOT_LE; EXP_MONO_LT_IMP], hyp;
  end;
  x <= y \/ n = 0 ==> x EXP n <= y EXP n [backward]
  proof
    now [first]
      assume x <= y [hyp2];
      thus x EXP n <= y EXP n by ASM_SIMP_TAC [EXP; LE_REFL; EXP_MONO_LE_IMP], hyp2;
    end;
    now [second]
      assume n = 0 [hyp3];
      thus x EXP n <= y EXP n by ASM_SIMP_TAC [EXP; LE_REFL; EXP_MONO_LE_IMP], hyp3;
    end;
  qed by STRIP_TAC, first, second;
qed by EQ_TAC, forward, backward;
|miz}));;

let EXP_MONO_LT = Miz3_inline.prove
 (`!x y n. x EXP n < y EXP n <=> x < y /\ ~(n = 0)`,
  ("@binding:arith.ml:1053:4:EXP_MONO_LT:0", {miz|forall x y n. x EXP n < y EXP n <=> x < y /\ ~(n = 0) by REWRITE_TAC [GSYM NOT_LE; EXP_MONO_LE; DE_MORGAN_THM];
|miz}));;

let EXP_MONO_EQ = Miz3_inline.prove
 (`!x y n. x EXP n = y EXP n <=> x = y \/ n = 0`,
  ("@binding:arith.ml:1057:4:EXP_MONO_EQ:0", {miz|forall x y n. x EXP n = y EXP n <=> x = y \/ n = 0 by (REWRITE_TAC [GSYM LE_ANTISYM; EXP_MONO_LE] THEN CONV_TAC TAUT);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Division and modulus, via existence proof of their basic property.        *)
(* ------------------------------------------------------------------------- *)

let DIVMOD_EXIST = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> ?q r. (m = q * n + r) /\ r < n`,
  ("@binding:arith.ml:1065:4:DIVMOD_EXIST:0", {miz|forall m n. ~(n = 0) ==> (exists q r. m = q * n + r /\ r < n)
proof
  let m n be num;
  assume ~(n = 0) [hyp];
  ((exists n'. (\r. exists q. m = q * n + r) n') <=>
   (exists n'.
        (\r. exists q. m = q * n + r) n' /\
        (forall m'. m' < n' ==> ~(\r. exists q. m = q * n + r) m')))
  ==> (exists q r. m = q * n + r /\ r < n) [sufficient]
  proof
    ((exists n' q. m = q * n + n') <=>
     (exists n'.
          (exists q. m = q * n + n') /\
          (forall m'. m' < n' ==> ~(exists q. m = q * n + m'))))
    ==> (exists q r. m = q * n + r /\ r < n) [sufficient2]
    proof
      ((exists n' q. m = q * n + n')
       ==> (exists n'.
                (exists q. m = q * n + n') /\
                (forall m'. m' < n' ==> ~(exists q. m = q * n + m'))))
      ==> (exists q r. m = q * n + r /\ r < n) [sufficient3]
      proof
        (forall n' q.
             m = q * n + n'
             ==> (exists n'.
                      (exists q. m = q * n + n') /\
                      (forall m'. m' < n' ==> ~(exists q. m = q * n + m'))))
        ==> (exists q r. m = q * n + r /\ r < n) [sufficient4]
        proof
          (m = 0 * n + m
           ==> (exists n'.
                    (exists q. m = q * n + n') /\
                    (forall m'. m' < n' ==> ~(exists q. m = q * n + m'))))
          ==> (exists q r. m = q * n + r /\ r < n) [sufficient5]
          proof
            (exists n'.
                 (exists q. m = q * n + n') /\
                 (forall m'. m' < n' ==> ~(exists q. m = q * n + m')))
            ==> (exists q r. m = q * n + r /\ r < n) [sufficient6]
            proof
              now [sufficient7]
                let r be num;
                thus (exists q. m = q * n + r) /\
                (forall m'. m' < r ==> ~(exists q. m = q * n + m'))
                ==> (exists q r. m = q * n + r /\ r < n)
                proof
                  now [sufficient8]
                    let q be num;
                    assume m = q * n + r [hyp2];
                    thus (forall m'. m' < r ==> ~(exists q. m = q * n + m'))
                    ==> (exists q r. m = q * n + r /\ r < n)
                    proof
                      (forall m'. m' < r ==> ~(exists q. m = q * n + m'))
                      ==> m = q * n + r /\ r < n [sufficient9]
                      proof
                        ~(m = q * n + r /\ r < n)
                        ==> ~(forall m'. m' < r ==> ~(exists q. m = q * n + m')) [sufficient10]
                        proof
                          n <= r
                          ==> ~(forall m'. m' < r ==> ~(exists q'. q * n + r = q' * n + m')) [sufficient11]
                          proof
                            now [sufficient12]
                              let d be num;
                              assume m = q * n + n + d [hyp3];
                              thus ~(forall m'. m' < n + d ==> ~(exists q'. q * n + n + d = q' * n + m'))
                              proof
                                exists m'. ~(m' < n + d ==> ~(exists q'. q * n + n + d = q' * n + m')) [sufficient13]
                                proof
                                  take d;
                                  exists q'. d < n + d /\ q * n + n + d = q' * n + d [sufficient14]
                                  proof
                                    take q + 1;
                                    d < n + d /\ q * n + n + d = (q * n + 1 * n) + d [sufficient15] by (REWRITE_TAC [MULT_CLAUSES; ADD_ASSOC; LT_ADDR] THEN ASM_REWRITE_TAC [GSYM NOT_LE; LE]), hyp, hyp3;
                                  qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient15;
                                qed by REWRITE_TAC [NOT_IMP; RIGHT_AND_EXISTS_THM], sufficient14;
                              qed by REWRITE_TAC [NOT_FORALL_THM], sufficient13;
                            end;
                          qed by DISCH_THEN
                            ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST_ALL_TAC)
                               (REWRITE_RULE [LE_EXISTS])), hyp, hyp2, sufficient12;
                        qed by ASM_REWRITE_TAC [NOT_LT], hyp, hyp2, sufficient11;
                      qed by CONV_TAC CONTRAPOS_CONV, hyp, hyp2, sufficient10;
                    qed by DISCH_THEN
                      (fun th ->
                         then_ (MAP_EVERY EXISTS_TAC [parse_term "q:num"; parse_term "r:num"])
                           (MP_TAC th)), hyp, hyp2, sufficient9;
                  end;
                qed by DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "q:num")) MP_TAC), hyp, sufficient8;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") MP_TAC), hyp, sufficient7;
          qed by REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], sufficient6;
        qed by DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "0"])), hyp, sufficient5;
      qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient4;
    qed by DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE), hyp, sufficient3;
  qed by BETA_TAC, hyp, sufficient2;
qed by MP_TAC (SPEC (parse_term "\\r. ?q. m = q * n + r") num_WOP), hyp, sufficient;
|miz}));;

let DIVMOD_EXIST_0 = Miz3_inline.prove
 (`!m n. ?q r. if n = 0 then q = 0 /\ r = m
               else m = q * n + r /\ r < n`,
  ("@binding:arith.ml:1085:4:DIVMOD_EXIST_0:0", {miz|!m n. (exists q r. if n = 0 then q = 0 /\ r = m else m = q * n + r /\ r < n)
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_SIMP_TAC [DIVMOD_EXIST; RIGHT_EXISTS_AND_THM; EXISTS_REFL], case_hyp;
  suppose ~(n = 0) [case_hyp2];
  qed by ASM_SIMP_TAC [DIVMOD_EXIST; RIGHT_EXISTS_AND_THM; EXISTS_REFL], case_hyp2;
end;
|miz}));;

let DIVISION_0 =  new_specification ["DIV"; "MOD"]
  (REWRITE_RULE[SKOLEM_THM] DIVMOD_EXIST_0);;

let DIVISION = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> (m = m DIV n * n + m MOD n) /\ m MOD n < n`,
  ("@binding:arith.ml:1094:4:DIVISION:0", {miz|forall m n. ~(n = 0) ==> m = m DIV n * n + m MOD n /\ m MOD n < n by MESON_TAC [DIVISION_0];
|miz}));;

let DIV_ZERO = Miz3_inline.prove
 (`!n. n DIV 0 = 0`,
  ("@binding:arith.ml:1098:4:DIV_ZERO:0", {miz|forall n. n DIV 0 = 0 by MESON_TAC [DIVISION_0];
|miz}));;

let MOD_ZERO = Miz3_inline.prove
 (`!n. n MOD 0 = n`,
  ("@binding:arith.ml:1102:4:MOD_ZERO:0", {miz|forall n. n MOD 0 = n by MESON_TAC [DIVISION_0];
|miz}));;

let DIVISION_SIMP = Miz3_inline.prove
 (`(!m n. m DIV n * n + m MOD n = m) /\
   (!m n. n * m DIV n + m MOD n = m)`,
  ("@binding:arith.ml:1106:4:DIVISION_SIMP:0", {miz|(forall m n. m DIV n * n + m MOD n = m) /\
(forall m n. n * m DIV n + m MOD n = m)
proof
  now [first]
    let n m be num;
    thus m DIV n * n + m MOD n = m
    proof
      cases;
      suppose n = 0 [case_hyp];
      qed by ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES], case_hyp;
      suppose ~(n = 0) [case_hyp2];
      qed by ASM_MESON_TAC [DIVISION; MULT_SYM], case_hyp2;
    end;
  end;
  now [second]
    let n m be num;
    thus n * m DIV n + m MOD n = m
    proof
      cases;
      suppose n = 0 [case_hyp3];
      qed by ASM_SIMP_TAC [DIV_ZERO; MOD_ZERO; MULT_CLAUSES; ADD_CLAUSES], case_hyp3;
      suppose ~(n = 0) [case_hyp4];
      qed by ASM_MESON_TAC [DIVISION; MULT_SYM], case_hyp4;
    end;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let EQ_DIVMOD = Miz3_inline.prove
 (`!p m n. m DIV p = n DIV p /\ m MOD p = n MOD p <=> m = n`,
  ("@binding:arith.ml:1113:4:EQ_DIVMOD:0", {miz|forall p m n. m DIV p = n DIV p /\ m MOD p = n MOD p <=> m = n by MESON_TAC [DIVISION_SIMP];
|miz}));;

let MOD_LT_EQ = Miz3_inline.prove
 (`!m n. m MOD n < n <=> ~(n = 0)`,
  ("@binding:arith.ml:1117:4:MOD_LT_EQ:0", {miz|forall m n. m MOD n < n <=> ~(n = 0) by MESON_TAC [DIVISION; LE_1; CONJUNCT1 LT];
|miz}));;

let MOD_LT_EQ_LT = Miz3_inline.prove
 (`!m n. m MOD n < n <=> 0 < n`,
  ("@binding:arith.ml:1121:4:MOD_LT_EQ_LT:0", {miz|forall m n. m MOD n < n <=> 0 < n by MESON_TAC [DIVISION; LE_1; CONJUNCT1 LT];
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
  ("@binding:arith.ml:1149:4:DIVMOD_UNIQ:0", {miz|forall m n q r. m = q * n + r /\ r < n ==> m DIV n = q /\ m MOD n = r
proof
  let m n q r be num;
  now [sufficient]
    assume q * n + r = m [hyp];
    assume r < n [hyp2];
    thus m DIV n = q /\ m MOD n = r
    proof
      exists m' n'.
          (m' = m DIV n * n' + m MOD n /\ m MOD n < n') /\
          m' = q * n' + r /\
          r < n' [sufficient2]
      proof
        (m = m DIV n * n + m MOD n /\ m MOD n < n) /\ m = q * n + r /\ r < n [sufficient3]
        proof
          m = m DIV n * n + m MOD n /\ m MOD n < n [sufficient4]
          proof
            ~(n = 0) [sufficient5]
            proof
              now [sufficient6]
                assume n = 0 [hyp3];
                thus false
                proof
                  r < n ==> false [sufficient7] by ASM_REWRITE_TAC [GSYM NOT_LE; LE_0], hyp3;
                qed by MATCH_MP_TAC, sufficient7, hyp2;
              end;
            qed by DISCH_TAC, hyp, hyp2, sufficient6;
          qed by MATCH_MP_TAC DIVISION, sufficient5;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
      qed by MAP_EVERY EXISTS_TAC [parse_term "m:num"; parse_term "n:num"], hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC DIVMOD_UNIQ_LEMMA, sufficient2;
  end;
qed by DISCH_THEN ((o) (CONJUNCTS_THEN ASSUME_TAC) GSYM), sufficient;
|miz}));;

let MOD_UNIQ = Miz3_inline.prove
 (`!m n q r. (m = q * n + r) /\ r < n ==> (m MOD n = r)`,
  ("@binding:arith.ml:1158:4:MOD_UNIQ:0", {miz|forall m n q r. m = q * n + r /\ r < n ==> m MOD n = r
proof
  let m n q r be num;
qed by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP DIVMOD_UNIQ th]);
|miz}));;

let DIV_UNIQ = Miz3_inline.prove
 (`!m n q r. (m = q * n + r) /\ r < n ==> (m DIV n = q)`,
  ("@binding:arith.ml:1163:4:DIV_UNIQ:0", {miz|forall m n q r. m = q * n + r /\ r < n ==> m DIV n = q
proof
  let m n q r be num;
qed by DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP DIVMOD_UNIQ th]);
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
  ("@binding:arith.ml:1183:4:MOD_LT:0", {miz|forall m n. m < n ==> m MOD n = m
proof
  let m n be num;
  assume m < n [hyp];
  exists q. m = q * n + m /\ m < n [sufficient]
  proof
    take 0;
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], hyp;
qed by MATCH_MP_TAC MOD_UNIQ, sufficient;
|miz}));;

let MOD_EQ_SELF = Miz3_inline.prove
 (`!m n. m MOD n = m <=> n = 0 \/ m < n`,
  ("@binding:arith.ml:1188:4:MOD_EQ_SELF:0", {miz|forall m n. m MOD n = m <=> n = 0 \/ m < n by MESON_TAC [MOD_ZERO; MOD_LT; DIVISION; LE_1];
|miz}));;

let MOD_CASES = Miz3_inline.prove
 (`!n p. n < 2 * p ==> n MOD p = if n < p then n else n - p`,
  ("@binding:arith.ml:1192:4:MOD_CASES:0", {miz|forall n p. n < 2 * p ==> n MOD p = (if n < p then n else n - p)
proof
  let n p be num;
  assume n < 2 * p [hyp];
  cases;
  suppose n < p [case_hyp];
  qed by ASM_SIMP_TAC [MOD_LT], case_hyp;
  suppose ~(n < p) [case_hyp2];
    n MOD p = n - p [reduced]
    proof
      exists q. n = q * p + n - p /\ n - p < p [sufficient]
      proof
        take 1;
        now [sufficient2]
          assume p <= n [hyp2];
          thus n = 1 * p + n - p /\ n - p < p
          proof
            thus n = 1 * p + n - p by (REWRITE_TAC [MULT_CLAUSES] THEN ASM_MESON_TAC [SUB_ADD; ADD_SYM]), hyp, hyp2;
            thus n - p < p by ASM_MESON_TAC [LT_ADD_RCANCEL; SUB_ADD; MULT_2; LT_ADD2], hyp, hyp2;
          end;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT]), hyp, case_hyp2, sufficient2;
    qed by MATCH_MP_TAC MOD_UNIQ, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let MOD_ADD_CASES = Miz3_inline.prove
 (`!m n p.
        m < p /\ n < p
        ==> (m + n) MOD p = if m + n < p then m + n else (m + n) - p`,
  ("@binding:arith.ml:1200:4:MOD_ADD_CASES:0", {miz|forall m n p.
    m < p /\ n < p
    ==> (m + n) MOD p = (if m + n < p then m + n else (m + n) - p)
proof
  let m n p be num;
  assume m < p /\ n < p [hyp];
  m + n < 2 * p [sufficient] by (REWRITE_TAC [MULT_2] THEN ASM_MESON_TAC [LT_ADD2]), hyp;
qed by MATCH_MP_TAC MOD_CASES, sufficient;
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
  ("@binding:arith.ml:1220:4:DIV_LE:0", {miz|forall m n. m DIV n <= m
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [DIV_ZERO; LE_0], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    m DIV n <= m DIV n * n + m MOD n [sufficient]
    proof
      ~(n = 0) ==> m DIV n <= m DIV n * n + m MOD n [sufficient2]
      proof
        forall n. ~(n = 0) ==> m DIV n <= m DIV n * n + m MOD n [sufficient3]
        proof
          ~(0 = 0) ==> m DIV 0 <= m DIV 0 * 0 + m MOD 0 [base] by REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD];
          now [step]
            let n be num;
            thus ~(SUC n = 0) ==> m DIV SUC n <= m DIV SUC n * SUC n + m MOD SUC n by REWRITE_TAC [MULT_CLAUSES; GSYM ADD_ASSOC; LE_ADD];
          end;
        qed by INDUCT_TAC, base, step;
      qed by SPEC_TAC ((parse_term "n:num"), (parse_term "n:num")), sufficient3;
    qed by MATCH_MP_TAC, sufficient2, case_hyp2;
  qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP DIVISION th]), case_hyp2, sufficient;
end;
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
        from REWRITE_TAC [LE_ADD; MULT_AC];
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
  ("@binding:arith.ml:1236:4:MOD_LE_TWICE:0", {miz|forall m n. 0 < m /\ m <= n ==> 2 * n MOD m <= n
proof
  let m n be num;
  assume 0 < m /\ m <= n [hyp];
  cases;
  suppose 2 * m <= n [case_hyp];
  qed by (TRANS_TAC LE_TRANS (parse_term "2 * m") THEN ASM_SIMP_TAC [LE_MULT_LCANCEL; DIVISION; LT_IMP_LE; LE_1]), hyp, case_hyp;
  suppose ~(2 * m <= n) [case_hyp2];
    now [sufficient]
      assume n < 2 * m [hyp2];
      thus 2 * n MOD m <= n
      proof
        2 * n MOD m <= m + n MOD m /\ m + n MOD m <= n [sufficient2]
        proof
          m + n MOD m <= n [sufficient3]
          proof
            n MOD m + m <= n [sufficient4]
            proof
              n MOD m = n - m [sufficient5]
              proof
                exists q. n = q * m + n - m /\ n - m < m [sufficient6]
                proof
                  take 1;
                  n - m + m < m + m [sufficient9] by ASM_SIMP_TAC [GSYM MULT_2; SUB_ADD], hyp, hyp2;
                  n - m < m [sufficient8] by ONCE_REWRITE_TAC
                    [MESON [LT_ADD_RCANCEL]
                       (parse_term "n - m:num < m <=> (n - m) + m < m + m")], sufficient9;
                  n = n - m + 1 * m /\ n - m < m [sufficient7] by ASM_SIMP_TAC [MULT_CLAUSES; SUB_ADD], hyp, hyp2, sufficient8;
                qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient7;
              qed by MATCH_MP_TAC MOD_UNIQ, sufficient6;
            qed by SUBGOAL_THEN (parse_term "n MOD m = n - m")
              (fun th -> ASM_SIMP_TAC [LE_REFL; SUB_ADD; th]), hyp, hyp2, sufficient5;
          qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient4;
        qed by ASM_SIMP_TAC [MULT_2; LE_ADD_RCANCEL; DIVISION; LT_IMP_LE; LE_1], hyp, hyp2, sufficient3;
      qed by TRANS_TAC LE_TRANS (parse_term "m + n MOD m"), hyp, hyp2, sufficient2;
    end;
  qed by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE]), hyp, case_hyp2, sufficient;
end;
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
  ("@binding:arith.ml:1258:4:DIV_LT:0", {miz|forall m n. m < n ==> m DIV n = 0
proof
  let m n be num;
  assume m < n [hyp];
  exists r. m = 0 * n + r /\ r < n [sufficient]
  proof
    take m;
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], hyp;
qed by MATCH_MP_TAC DIV_UNIQ, sufficient;
|miz}));;

let MOD_MOD = Miz3_inline.prove
 (`!m n p. (m MOD (n * p)) MOD n = m MOD n`,
  ("@binding:arith.ml:1263:4:MOD_MOD:0", {miz|forall m n p. m MOD (n * p) MOD n = m MOD n
proof
  let m n p be num;
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    cases;
    suppose n = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES], case_hyp3;
    suppose ~(n = 0) [case_hyp4];
      m MOD n = m MOD (n * p) MOD n [sufficient]
      proof
        exists q. m = m MOD (n * p) + q * n [sufficient2]
        proof
          take m DIV (n * p) * p;
          (~(n * p = 0)
           ==> m = m DIV (n * p) * n * p + m MOD (n * p) /\ m MOD (n * p) < n * p)
          ==> m = m MOD (n * p) + (m DIV (n * p) * p) * n [sufficient3] by (ASM_REWRITE_TAC [MULT_EQ_0; MULT_AC; ADD_AC] THEN DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])), case_hyp2, case_hyp4;
        qed by MP_TAC (SPECL [parse_term "m:num"; parse_term "n * p:num"] DIVISION), case_hyp2, case_hyp4, sufficient3;
      qed by MATCH_MP_TAC MOD_EQ, sufficient2;
    qed by CONV_TAC SYM_CONV, case_hyp2, case_hyp4, sufficient;
  end;
end;
|miz}));;

let MOD_MOD_REFL = Miz3_inline.prove
 (`!m n. (m MOD n) MOD n = m MOD n`,
  ("@binding:arith.ml:1274:4:MOD_MOD_REFL:0", {miz|forall m n. m MOD n MOD n = m MOD n
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO], case_hyp;
  suppose ~(n = 0) [case_hyp2];
  qed by (MP_TAC
    (SPECL [parse_term "m:num"; parse_term "n:num"; parse_term "1"] MOD_MOD) THEN ASM_REWRITE_TAC [MULT_CLAUSES; MULT_EQ_0]), case_hyp2;
end;
|miz}));;

let MOD_MOD_LE = Miz3_inline.prove
 (`!m n p. ~(n = 0) /\ n <= p ==> (m MOD n) MOD p = m MOD n`,
  ("@binding:arith.ml:1281:4:MOD_MOD_LE:0", {miz|forall m n p. ~(n = 0) /\ n <= p ==> m MOD n MOD p = m MOD n
proof
  let m n p be num;
  assume ~(n = 0) /\ n <= p [hyp];
  m MOD n < p [sufficient] by ASM_MESON_TAC [DIVISION; LTE_TRANS], hyp;
qed by MATCH_MP_TAC MOD_LT, sufficient;
|miz}));;

let MOD_EVEN_2 = Miz3_inline.prove
 (`!m n. EVEN n ==> m MOD n MOD 2 = m MOD 2`,
  ("@binding:arith.ml:1286:4:MOD_EVEN_2:0", {miz|forall m n. EVEN n ==> m MOD n MOD 2 = m MOD 2 by SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; MOD_MOD];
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
  ("@binding:arith.ml:1311:4:MOD_EXISTS:0", {miz|forall m n.
    (exists q. m = n * q) <=> (if n = 0 then m = 0 else m MOD n = 0)
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    (exists q. m = n * q) <=> m MOD n = 0 [reduced]
    proof
      (exists q. m = n * q) ==> m MOD n = 0 [forward]
      proof
        assume exists q. m = n * q [given];
        consider q such that m = n * q [given_fact] by MESON_TAC, given;
      qed by ASM_SIMP_TAC [MOD_MULT], given_fact;
      now [backward]
        assume m MOD n = 0 [hyp];
        thus exists q. m = n * q
        proof
          take m DIV n;
          m = m DIV n * n + m MOD n [first] by ASM_MESON_TAC [DIVISION], case_hyp2, hyp;
          m DIV n * n + m MOD n = n * m DIV n [second] by ASM_REWRITE_TAC [ADD_CLAUSES; MULT_AC], hyp;
        qed by SUBGOAL_THEN (parse_term "m = (m DIV n) * n + m MOD n")
          (fun th -> GEN_REWRITE_TAC LAND_CONV [th]), case_hyp2, hyp, first, second;
      end;
    qed by EQ_TAC, forward, backward;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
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
  ("@binding:arith.ml:1332:4:RDIV_LT_EQ:0", {miz|forall a b n. ~(a = 0) ==> (b DIV a < n <=> b < a * n) by SIMP_TAC [GSYM NOT_LE; LE_RDIV_EQ];
|miz}));;

let LE_LDIV_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (b DIV a <= n <=> b < a * (n + 1))`,
  ("@binding:arith.ml:1336:4:LE_LDIV_EQ:0", {miz|forall a b n. ~(a = 0) ==> (b DIV a <= n <=> b < a * (n + 1))
proof
  let a b n be num;
  assume ~(a = 0) [hyp];
  ~(SUC n <= b DIV a) <=> b < a * (n + 1) [sufficient2] by (ASM_SIMP_TAC [LE_RDIV_EQ] THEN REWRITE_TAC [NOT_LT; NOT_LE; ADD1]), hyp;
  ~(n < b DIV a) <=> b < a * (n + 1) [sufficient] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM LE_SUC_LT], hyp, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM NOT_LT], sufficient;
|miz}));;

let LDIV_LT_EQ = Miz3_inline.prove
 (`!a b n. ~(a = 0) ==> (n < b DIV a <=> a * (n + 1) <= b)`,
  ("@binding:arith.ml:1342:4:LDIV_LT_EQ:0", {miz|forall a b n. ~(a = 0) ==> (n < b DIV a <=> a * (n + 1) <= b) by SIMP_TAC [GSYM NOT_LE; LE_LDIV_EQ];
|miz}));;

let LE_LDIV = Miz3_inline.prove
 (`!a b n. ~(a = 0) /\ b <= a * n ==> b DIV a <= n`,
  ("@binding:arith.ml:1346:4:LE_LDIV:0", {miz|forall a b n. ~(a = 0) /\ b <= a * n ==> b DIV a <= n by (SIMP_TAC [LE_LDIV_EQ; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN MESON_TAC [LT_ADD; LT_NZ; LET_TRANS]);
|miz}));;

let DIV_MONO = Miz3_inline.prove
 (`!m n p. m <= n ==> m DIV p <= n DIV p`,
  ("@binding:arith.ml:1351:4:DIV_MONO:0", {miz|forall m n p. m <= n ==> m DIV p <= n DIV p
proof
  let m n p be num;
  assume m <= n [hyp];
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [DIV_ZERO; LE_REFL], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    forall k. k <= m DIV p ==> k <= n DIV p [sufficient] by (ASM_SIMP_TAC [LE_RDIV_EQ] THEN ASM_MESON_TAC [LE_TRANS]), hyp, case_hyp2;
  qed by MATCH_MP_TAC
    (MESON [LE_REFL] (parse_term "(!k:num. k <= a ==> k <= b) ==> a <= b")), sufficient;
end;
|miz}));;

let DIV_MONO_LT = Miz3_inline.prove
 (`!m n p. ~(p = 0) /\ m + p <= n ==> m DIV p < n DIV p`,
  ("@binding:arith.ml:1358:4:DIV_MONO_LT:0", {miz|forall m n p. ~(p = 0) /\ m + p <= n ==> m DIV p < n DIV p
proof
  let m n p be num;
  assume ~(p = 0) /\ m + p <= n [hyp];
  forall k. k <= m DIV p ==> k + 1 <= n DIV p [sufficient] by (ASM_SIMP_TAC [LE_RDIV_EQ; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_MESON_TAC [LE_REFL; LE_TRANS; LE_ADD2; ADD_SYM]), hyp;
qed by MATCH_MP_TAC
  (MESON [ADD1; LE_SUC_LT; LE_REFL]
     (parse_term "(!k:num. k <= a ==> k + 1 <= b) ==> a < b")), sufficient;
|miz}));;

let DIV_EQ_0 = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> ((m DIV n = 0) <=> m < n)`,
  ("@binding:arith.ml:1365:4:DIV_EQ_0:0", {miz|forall m n. ~(n = 0) ==> (m DIV n = 0 <=> m < n)
proof
  now [first]
    let m n be num;
    assume ~(n = 0) [hyp];
    assume m DIV n = 0 [hyp2];
    thus m < n
    proof
      m DIV n * n + m MOD n < n [sufficient] by ASM_SIMP_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVISION], hyp, hyp2;
    qed by FIRST_ASSUM
      ((o) ((o) ((o) SUBST1_TAC CONJUNCT1) (SPEC (parse_term "m:num")))
         (MATCH_MP DIVISION)), hyp, hyp2, sufficient;
  end;
  now [second]
    let m n be num;
    assume m < n [hyp4];
    thus m DIV n = 0
    proof
      exists r. m = 0 * n + r /\ r < n [sufficient2]
      proof
        take m;
      qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], hyp4;
    qed by MATCH_MP_TAC DIV_UNIQ, sufficient2;
  end;
qed by REPEAT (orelse_ STRIP_TAC EQ_TAC), first, second;
|miz}));;

let MOD_DIV_EQ_0 = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> (m MOD n) DIV n = 0`,
  ("@binding:arith.ml:1373:4:MOD_DIV_EQ_0:0", {miz|forall m n. ~(n = 0) ==> (m MOD n) DIV n = 0
proof
  let m n be num;
qed by DISCH_THEN (fun th -> IMP_REWRITE_TAC [th; DIV_EQ_0; MOD_LT_EQ]);
|miz}));;

let MOD_EQ_0 = Miz3_inline.prove
 (`!m n. (m MOD n = 0) <=> ?q. m = q * n`,
  ("@binding:arith.ml:1378:4:MOD_EQ_0:0", {miz|forall m n. m MOD n = 0 <=> (exists q. m = q * n)
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    now [first]
      assume m MOD n = 0 [hyp];
      thus exists q. m = q * n
      proof
        exists q. m DIV n * n + m MOD n = q * n [sufficient] by (ASM_SIMP_TAC [MULT_CLAUSES; ADD_CLAUSES; DIVISION] THEN MESON_TAC []), case_hyp2, hyp;
      qed by FIRST_ASSUM
        ((o) ((o) ((o) SUBST1_TAC CONJUNCT1) (SPEC (parse_term "m:num")))
           (MATCH_MP DIVISION)), case_hyp2, hyp, sufficient;
    end;
    now [second]
      let q be num;
      assume m = q * n [hyp2];
      thus m MOD n = 0
      proof
        exists q. m = q * n + 0 /\ 0 < n [sufficient2] by (ASM_SIMP_TAC [ADD_CLAUSES; MULT_AC] THEN ASM_MESON_TAC [NOT_LE; CONJUNCT1 LE]), case_hyp2, hyp2;
      qed by MATCH_MP_TAC MOD_UNIQ, sufficient2;
    end;
  qed by REPEAT (orelse_ STRIP_TAC EQ_TAC), case_hyp2, first, second;
end;
|miz}));;

let DIV_EQ_SELF = Miz3_inline.prove
 (`!m n. m DIV n = m <=> m = 0 \/ n = 1`,
  ("@binding:arith.ml:1388:4:DIV_EQ_SELF:0", {miz|forall m n. m DIV n = m <=> m = 0 \/ n = 1
proof
  let m n be num;
  cases;
  suppose m = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [DIV_0], case_hyp;
  suppose ~(m = 0) [case_hyp2];
    m DIV n = m <=> n = 1 [sufficient]
    proof
      cases;
      suppose n = 1 [case_hyp3];
      qed by ASM_REWRITE_TAC [DIV_1], case_hyp3;
      suppose ~(n = 1) [case_hyp4];
        ~(m DIV n = m) [sufficient2]
        proof
          cases;
          suppose n = 0 [case_hyp5];
          qed by ASM_REWRITE_TAC [DIV_ZERO], case_hyp2, case_hyp5;
          suppose ~(n = 0) [case_hyp6];
            1 < n [sufficient6] by (REWRITE_TAC [GSYM NOT_LE; ONE; LE] THEN ASM_REWRITE_TAC [GSYM ONE]), case_hyp2, case_hyp4, case_hyp6;
            1 * m < n * m [sufficient5] by ASM_REWRITE_TAC [LT_MULT_RCANCEL], case_hyp2, case_hyp4, case_hyp6, sufficient6;
            m < n * m [sufficient4] by GEN_REWRITE_TAC LAND_CONV [GSYM (el 2 (CONJUNCTS MULT_CLAUSES))], case_hyp2, case_hyp4, case_hyp6, sufficient5;
            m DIV n < m [sufficient3] by ASM_SIMP_TAC [RDIV_LT_EQ], case_hyp2, case_hyp4, case_hyp6, sufficient4;
          qed by MATCH_MP_TAC LT_IMP_NE, sufficient3;
        end;
      qed by ASM_REWRITE_TAC [DIV_1], case_hyp2, case_hyp4, sufficient2;
    end;
  qed by ASM_REWRITE_TAC [DIV_0], case_hyp2, sufficient;
end;
|miz}));;

let MOD_REFL = Miz3_inline.prove
 (`!n. n MOD n = 0`,
  ("@binding:arith.ml:1398:4:MOD_REFL:0", {miz|forall n. n MOD n = 0 by (SIMP_TAC [MOD_EQ_0] THEN MESON_TAC [MULT_CLAUSES]);
|miz}));;

let EVEN_MOD = Miz3_inline.prove
 (`!n. EVEN(n) <=> n MOD 2 = 0`,
  ("@binding:arith.ml:1402:4:EVEN_MOD:0", {miz|forall n. EVEN n <=> n MOD 2 = 0 by (REWRITE_TAC [EVEN_EXISTS; MOD_EQ_0] THEN MESON_TAC [MULT_SYM]);
|miz}));;

let ODD_MOD = Miz3_inline.prove
 (`!n. ODD(n) <=> n MOD 2 = 1`,
  ("@binding:arith.ml:1406:4:ODD_MOD:0", {miz|forall n. ODD n <=> n MOD 2 = 1
proof
  let n be num;
  ~(n MOD 2 = 0) <=> n MOD 2 = 1 [sufficient]
  proof
    n MOD 2 < 2 [first] by SIMP_TAC [DIVISION; TWO; NOT_SUC];
    n MOD 2 < 2 ==> (~(n MOD 2 = 0) <=> n MOD 2 = 1) [second]
    proof
      forall n. n < 2 ==> (~(n = 0) <=> n = 1) [sufficient2] by (REWRITE_TAC [TWO; ONE; LT] THEN MESON_TAC [NOT_SUC]);
    qed by SPEC_TAC ((parse_term "n MOD 2"), (parse_term "n:num")), sufficient2;
  qed by SUBGOAL_THEN (parse_term "n MOD 2 < 2") MP_TAC, first, second;
qed by REWRITE_TAC [GSYM NOT_EVEN; EVEN_MOD], sufficient;
|miz}));;

let MOD_2_CASES = Miz3_inline.prove
 (`!n. n MOD 2 = if EVEN n then 0 else 1`,
  ("@binding:arith.ml:1414:4:MOD_2_CASES:0", {miz|forall n. n MOD 2 = (if EVEN n then 0 else 1) by MESON_TAC [EVEN_MOD; ODD_MOD; NOT_ODD];
|miz}));;

let EVEN_MOD_EVEN = Miz3_inline.prove
 (`!m n. EVEN n ==> (EVEN(m MOD n) <=> EVEN m)`,
  ("@binding:arith.ml:1418:4:EVEN_MOD_EVEN:0", {miz|forall m n. EVEN n ==> (EVEN (m MOD n) <=> EVEN m)
proof
  let m n be num;
  assume EVEN n [hyp];
qed by (REWRITE_TAC [EVEN_MOD] THEN ASM_SIMP_TAC [MOD_EVEN_2]), hyp;
|miz}));;

let ODD_MOD_EVEN = Miz3_inline.prove
 (`!m n. EVEN n ==> (ODD(m MOD n) <=> ODD m)`,
  ("@binding:arith.ml:1423:4:ODD_MOD_EVEN:0", {miz|forall m n. EVEN n ==> (ODD (m MOD n) <=> ODD m) by SIMP_TAC [GSYM NOT_EVEN; EVEN_MOD_EVEN];
|miz}));;

let HALF_DOUBLE = Miz3_inline.prove
 (`(!n. (2 * n) DIV 2 = n) /\ (!n. (n * 2) DIV 2 = n)`,
  ("@binding:arith.ml:1427:4:HALF_DOUBLE:0", {miz|(forall n. (2 * n) DIV 2 = n) /\ (forall n. (n * 2) DIV 2 = n) by (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [MULT_SYM] THEN SIMP_TAC [DIV_MULT; TWO; NOT_SUC]);
|miz}));;

let DOUBLE_HALF = Miz3_inline.prove
 (`(!n. EVEN n ==> 2 * n DIV 2 = n) /\
   (!n. EVEN n ==> n DIV 2 * 2 = n)`,
  ("@binding:arith.ml:1432:4:DOUBLE_HALF:0", {miz|(forall n. EVEN n ==> 2 * n DIV 2 = n) /\
(forall n. EVEN n ==> n DIV 2 * 2 = n) by (SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; HALF_DOUBLE] THEN REWRITE_TAC [MULT_SYM]);
|miz}));;

let MOD_MULT_RMOD = Miz3_inline.prove
 (`!m n p. (m * (p MOD n)) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1438:4:MOD_MULT_RMOD:0", {miz|forall m n p. (m * p MOD n) MOD n = (m * p) MOD n
proof
  let m n p be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    (m * p) MOD n = (m * p MOD n) MOD n [sufficient]
    proof
      exists q. m * p = m * p MOD n + q * n [sufficient2]
      proof
        take m * p DIV n;
        p = p MOD n + p DIV n * n [sufficient5] by (ONCE_REWRITE_TAC [ADD_SYM] THEN ASM_SIMP_TAC [DIVISION]), case_hyp2;
        m = 0 \/ p = p MOD n + p DIV n * n [sufficient4] by DISJ2_TAC, case_hyp2, sufficient5;
        m * p = m * (p MOD n + p DIV n * n) [sufficient3] by REWRITE_TAC [EQ_MULT_LCANCEL], sufficient4;
      qed by REWRITE_TAC [GSYM MULT_ASSOC; GSYM LEFT_ADD_DISTRIB], sufficient3;
    qed by MATCH_MP_TAC MOD_EQ, sufficient2;
  qed by CONV_TAC SYM_CONV, case_hyp2, sufficient;
end;
|miz}));;

let MOD_MULT_LMOD = Miz3_inline.prove
 (`!m n p. ((m MOD n) * p) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1446:4:MOD_MULT_LMOD:0", {miz|forall m n p. (m MOD n * p) MOD n = (m * p) MOD n by (ONCE_REWRITE_TAC [MULT_SYM] THEN SIMP_TAC [MOD_MULT_RMOD]);
|miz}));;

let MOD_MULT_MOD2 = Miz3_inline.prove
 (`!m n p. ((m MOD n) * (p MOD n)) MOD n = (m * p) MOD n`,
  ("@binding:arith.ml:1450:4:MOD_MULT_MOD2:0", {miz|forall m n p. (m MOD n * p MOD n) MOD n = (m * p) MOD n by SIMP_TAC [MOD_MULT_RMOD; MOD_MULT_LMOD];
|miz}));;

let MOD_EXP_MOD = Miz3_inline.prove
 (`!m n p. ((m MOD n) EXP p) MOD n = (m EXP p) MOD n`,
  ("@binding:arith.ml:1454:4:MOD_EXP_MOD:0", {miz|forall m n p. (m MOD n) EXP p MOD n = m EXP p MOD n
proof
  let m n p be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    forall p. (m MOD n) EXP p MOD n = m EXP p MOD n [sufficient]
    proof
      (m MOD n) EXP 0 MOD n = m EXP 0 MOD n [base] by ASM_REWRITE_TAC [EXP];
      now [step]
        let p be num;
        assume (m MOD n) EXP p MOD n = m EXP p MOD n [hyp];
        thus (m MOD n) EXP SUC p MOD n = m EXP SUC p MOD n
        proof
          (m MOD n * (m MOD n) EXP p) MOD n = (m * m EXP p) MOD n [sufficient2]
          proof
            (m * (m MOD n) EXP p) MOD n = (m * m EXP p) MOD n [sufficient3]
            proof
              exists y. (m * (m MOD n) EXP p) MOD n = y /\ y = (m * m EXP p) MOD n [sufficient4]
              proof
                take (m * (m MOD n) EXP p MOD n) MOD n;
                thus (m * (m MOD n) EXP p) MOD n = (m * (m MOD n) EXP p MOD n) MOD n by ASM_SIMP_TAC [MOD_MULT_RMOD];
                thus (m * (m MOD n) EXP p MOD n) MOD n = (m * m EXP p) MOD n by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [MOD_MULT_RMOD]), case_hyp2, hyp;
              end;
            qed by MATCH_MP_TAC EQ_TRANS, sufficient4;
          qed by ASM_SIMP_TAC [MOD_MULT_LMOD], case_hyp2, hyp, sufficient3;
        qed by ASM_REWRITE_TAC [EXP], case_hyp2, hyp, sufficient2;
      end;
    qed by INDUCT_TAC, base, step;
  qed by SPEC_TAC ((parse_term "p:num"), (parse_term "p:num")), case_hyp2, sufficient;
end;
|miz}));;

let MOD_MULT_ADD = Miz3_inline.prove
 (`(!m n p. (m * n + p) MOD n = p MOD n) /\
   (!m n p. (n * m + p) MOD n = p MOD n) /\
   (!m n p. (p + m * n) MOD n = p MOD n) /\
   (!m n p. (p + n * m) MOD n = p MOD n)`,
  ("@binding:arith.ml:1464:4:MOD_MULT_ADD:0", {miz|(forall m n p. (m * n + p) MOD n = p MOD n) /\
(forall m n p. (n * m + p) MOD n = p MOD n) /\
(forall m n p. (p + m * n) MOD n = p MOD n) /\
(forall m n p. (p + n * m) MOD n = p MOD n)
proof
  ((forall m n p. (m * n + p) MOD n = p MOD n)
   ==> (forall m n p. (n * m + p) MOD n = p MOD n) /\
       (forall m n p. (p + m * n) MOD n = p MOD n) /\
       (forall m n p. (p + n * m) MOD n = p MOD n)) /\
  (forall m n p. (m * n + p) MOD n = p MOD n) [sufficient]
  proof
    thus (forall m n p. (m * n + p) MOD n = p MOD n)
    ==> (forall m n p. (n * m + p) MOD n = p MOD n) /\
        (forall m n p. (p + m * n) MOD n = p MOD n) /\
        (forall m n p. (p + n * m) MOD n = p MOD n) by SIMP_TAC [MULT_AC; ADD_AC];
    thus forall m n p. (m * n + p) MOD n = p MOD n
    proof
      let m n p be num;
      cases;
      suppose n = 0 [case_hyp];
      qed by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], case_hyp;
      suppose ~(n = 0) [case_hyp2];
        exists q. m * n + p = q * n + p MOD n /\ p MOD n < n [sufficient2]
        proof
          take m + p DIV n;
        qed by ASM_SIMP_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC; EQ_ADD_LCANCEL; DIVISION], case_hyp2;
      qed by MATCH_MP_TAC MOD_UNIQ, sufficient2;
    end;
  end;
qed by MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q")), sufficient;
|miz}));;

let DIV_MULT_ADD = Miz3_inline.prove
 (`(!a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n) /\
   (!a b n. ~(n = 0) ==> (n * a + b) DIV n = a + b DIV n) /\
   (!a b n. ~(n = 0) ==> (b + a * n) DIV n = b DIV n + a) /\
   (!a b n. ~(n = 0) ==> (b + n * a) DIV n = b DIV n + a)`,
  ("@binding:arith.ml:1475:4:DIV_MULT_ADD:0", {miz|(forall a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n) /\
(forall a b n. ~(n = 0) ==> (n * a + b) DIV n = a + b DIV n) /\
(forall a b n. ~(n = 0) ==> (b + a * n) DIV n = b DIV n + a) /\
(forall a b n. ~(n = 0) ==> (b + n * a) DIV n = b DIV n + a)
proof
  ((forall a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n)
   ==> (forall a b n. ~(n = 0) ==> (n * a + b) DIV n = a + b DIV n) /\
       (forall a b n. ~(n = 0) ==> (b + a * n) DIV n = b DIV n + a) /\
       (forall a b n. ~(n = 0) ==> (b + n * a) DIV n = b DIV n + a)) /\
  (forall a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n) [sufficient]
  proof
    thus (forall a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n)
    ==> (forall a b n. ~(n = 0) ==> (n * a + b) DIV n = a + b DIV n) /\
        (forall a b n. ~(n = 0) ==> (b + a * n) DIV n = b DIV n + a) /\
        (forall a b n. ~(n = 0) ==> (b + n * a) DIV n = b DIV n + a) by SIMP_TAC [MULT_AC; ADD_AC];
    thus forall a b n. ~(n = 0) ==> (a * n + b) DIV n = a + b DIV n
    proof
      let a b n be num;
      assume ~(n = 0) [hyp];
      exists r. a * n + b = (a + b DIV n) * n + r /\ r < n [sufficient2]
      proof
        take b MOD n;
      qed by (REWRITE_TAC [RIGHT_ADD_DISTRIB; GSYM ADD_ASSOC] THEN ASM_MESON_TAC [DIVISION]), hyp;
    qed by MATCH_MP_TAC DIV_UNIQ, sufficient2;
  end;
qed by MATCH_MP_TAC (TAUT (parse_term "(p ==> q) /\\ p ==> p /\\ q")), sufficient;
|miz}));;

let MOD_ADD_MOD = Miz3_inline.prove
 (`!a b n. (a MOD n + b MOD n) MOD n = (a + b) MOD n`,
  ("@binding:arith.ml:1486:4:MOD_ADD_MOD:0", {miz|forall a b n. (a MOD n + b MOD n) MOD n = (a + b) MOD n
proof
  let a b n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    (a + b) MOD n = (a MOD n + b MOD n) MOD n [sufficient]
    proof
      exists q. a + b = (a MOD n + b MOD n) + q * n [sufficient2]
      proof
        take a DIV n + b DIV n;
        a = a DIV n * n + a MOD n [first] by ASM_SIMP_TAC [DIVISION], case_hyp2;
        b = b DIV n * n + b MOD n [second] by ASM_SIMP_TAC [DIVISION], case_hyp2;
        a + b = (a DIV n * n + a MOD n) + b DIV n * n + b MOD n [sufficient4] by BINOP_TAC, case_hyp2, first, second;
        a + b = (a MOD n + b MOD n) + a DIV n * n + b DIV n * n [sufficient3] by ONCE_REWRITE_TAC
          [AC ADD_AC (parse_term "(a + b) + (c + d) = (c + a) + (d + b)")], sufficient4;
      qed by REWRITE_TAC [RIGHT_ADD_DISTRIB], sufficient3;
    qed by MATCH_MP_TAC MOD_EQ, sufficient2;
  qed by CONV_TAC SYM_CONV, case_hyp2, sufficient;
end;
|miz}));;

let DIV_ADD_MOD = Miz3_inline.prove
 (`!a b n. ~(n = 0)
           ==> (((a + b) MOD n = a MOD n + b MOD n) <=>
                ((a + b) DIV n = a DIV n + b DIV n))`,
  ("@binding:arith.ml:1495:4:DIV_ADD_MOD:0", {miz|forall a b n.
    ~(n = 0)
    ==> ((a + b) MOD n = a MOD n + b MOD n <=>
         (a + b) DIV n = a DIV n + b DIV n)
proof
  let a b n be num;
  assume ~(n = 0) [hyp];
  (forall m. m = m DIV n * n + m MOD n /\ m MOD n < n)
  ==> ((a + b) MOD n = a MOD n + b MOD n <=>
       (a + b) DIV n = a DIV n + b DIV n) [sufficient]
  proof
    b = b DIV n * n + b MOD n
    ==> a = a DIV n * n + a MOD n
    ==> a + b = (a + b) DIV n * n + (a + b) MOD n
    ==> ((a + b) MOD n = a MOD n + b MOD n <=>
         (a + b) DIV n = a DIV n + b DIV n) [sufficient2]
    proof
      a + b = (a DIV n * n + a MOD n) + b DIV n * n + b MOD n
      ==> a + b = (a + b) DIV n * n + (a + b) MOD n
      ==> ((a + b) MOD n = a MOD n + b MOD n <=>
           (a + b) DIV n = a DIV n + b DIV n) [sufficient3]
      proof
        (a DIV n * n + a MOD n) + b DIV n * n + b MOD n =
        (a + b) DIV n * n + (a + b) MOD n
        ==> ((a + b) MOD n = a MOD n + b MOD n <=>
             (a + b) DIV n = a DIV n + b DIV n) [sufficient4]
        proof
          (a DIV n * n + b DIV n * n) + a MOD n + b MOD n =
          (a + b) DIV n * n + (a + b) MOD n
          ==> ((a + b) MOD n = a MOD n + b MOD n <=>
               (a + b) DIV n = a DIV n + b DIV n) [sufficient5]
          proof
            (a DIV n + b DIV n) * n + a MOD n + b MOD n =
            (a + b) DIV n * n + (a + b) MOD n
            ==> ((a + b) MOD n = a MOD n + b MOD n <=>
                 (a + b) DIV n = a DIV n + b DIV n) [sufficient6]
            proof
              now [first]
                assume (a + b) MOD n = a MOD n + b MOD n [hyp2];
                thus (a DIV n + b DIV n) * n + a MOD n + b MOD n =
                (a + b) DIV n * n + (a + b) MOD n
                ==> (a + b) DIV n = a DIV n + b DIV n by (ASM_REWRITE_TAC [EQ_ADD_RCANCEL; EQ_ADD_LCANCEL; EQ_MULT_RCANCEL] THEN REWRITE_TAC [EQ_SYM_EQ]), hyp, hyp2;
              end;
              now [second]
                assume (a + b) DIV n = a DIV n + b DIV n [hyp3];
                thus (a DIV n + b DIV n) * n + a MOD n + b MOD n =
                (a + b) DIV n * n + (a + b) MOD n
                ==> (a + b) MOD n = a MOD n + b MOD n by (ASM_REWRITE_TAC [EQ_ADD_RCANCEL; EQ_ADD_LCANCEL; EQ_MULT_RCANCEL] THEN REWRITE_TAC [EQ_SYM_EQ]), hyp, hyp3;
              end;
            qed by DISCH_THEN (fun th -> then_ (then_ EQ_TAC DISCH_TAC) (MP_TAC th)), hyp, first, second;
          qed by REWRITE_TAC [GSYM RIGHT_ADD_DISTRIB], sufficient6;
        qed by ONCE_REWRITE_TAC
          [AC ADD_AC (parse_term "(a + b) + c + d = (a + c) + (b + d)")], sufficient5;
      qed by DISCH_THEN (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [th]), hyp, sufficient4;
    qed by DISCH_THEN
      (fun th1 ->
         DISCH_THEN
           (fun th2 -> MP_TAC (MK_COMB ((AP_TERM (parse_term "(+)") th2), th1)))), hyp, sufficient3;
  qed by DISCH_THEN
    (fun th ->
       MAP_EVERY ((o) ((o) MP_TAC CONJUNCT1) (C SPEC th))
         [parse_term "a + b:num"; parse_term "a:num"; parse_term "b:num"]), hyp, sufficient2;
qed by FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION)), hyp, sufficient;
|miz}));;

let MOD_ADD_EQ_EQ = Miz3_inline.prove
 (`!n x y. (x + y) MOD n = x MOD n + y MOD n <=>
           n = 0 \/ x MOD n + y MOD n < n`,
  ("@binding:arith.ml:1511:4:MOD_ADD_EQ_EQ:0", {miz|forall n x y.
    (x + y) MOD n = x MOD n + y MOD n <=>
    n = 0 \/ x MOD n + y MOD n < n by MESON_TAC [MOD_ZERO; MOD_EQ_SELF; MOD_ADD_MOD];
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
  ("@binding:arith.ml:1521:4:DIV_ADD_EQ:0", {miz|forall n x y.
    x MOD n + y MOD n < n ==> (x + y) DIV n = x DIV n + y DIV n by SIMP_TAC [DIV_ADD_EQ_EQ];
|miz}));;

let MOD_ADD_EQ = Miz3_inline.prove
 (`!n x y. x MOD n + y MOD n < n ==> (x + y) MOD n = x MOD n + y MOD n`,
  ("@binding:arith.ml:1525:4:MOD_ADD_EQ:0", {miz|forall n x y.
    x MOD n + y MOD n < n ==> (x + y) MOD n = x MOD n + y MOD n by SIMP_TAC [MOD_ADD_EQ_EQ];
|miz}));;

let DIV_REFL = Miz3_inline.prove
 (`!n. ~(n = 0) ==> (n DIV n = 1)`,
  ("@binding:arith.ml:1529:4:DIV_REFL:0", {miz|forall n. ~(n = 0) ==> n DIV n = 1
proof
  let n be num;
  assume ~(n = 0) [hyp];
  exists r. n = 1 * n + r /\ r < n [sufficient]
  proof
    take 0;
    0 < n [sufficient2]
    proof
      ~(n = 0) ==> 0 < n [sufficient3]
      proof
        forall n. ~(n = 0) ==> 0 < n [sufficient4]
        proof
          ~(0 = 0) ==> 0 < 0 [base] by REWRITE_TAC [LT_0];
          now [step]
            let n be num;
            thus ~(SUC n = 0) ==> 0 < SUC n by REWRITE_TAC [LT_0];
          end;
        qed by INDUCT_TAC, base, step;
      qed by SPEC_TAC ((parse_term "n:num"), (parse_term "n:num")), sufficient4;
    qed by MATCH_MP_TAC, sufficient3, hyp;
  qed by REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES], sufficient2;
qed by MATCH_MP_TAC DIV_UNIQ, sufficient;
|miz}));;

let MOD_LE = Miz3_inline.prove
 (`!m n. m MOD n <= m`,
  ("@binding:arith.ml:1536:4:MOD_LE:0", {miz|forall m n. m MOD n <= m
proof
  let m n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO; LE_REFL], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    m MOD n <= m DIV n * n + m MOD n [sufficient] by (ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [LE_ADD]), case_hyp2;
  qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [MATCH_MP DIVISION th]), case_hyp2, sufficient;
end;
|miz}));;

let DIV_MONO2 = Miz3_inline.prove
 (`!m n p. ~(p = 0) /\ p <= m ==> n DIV m <= n DIV p`,
  ("@binding:arith.ml:1544:4:DIV_MONO2:0", {miz|forall m n p. ~(p = 0) /\ p <= m ==> n DIV m <= n DIV p
proof
  let m n p be num;
  assume ~(p = 0) /\ p <= m [hyp];
  p * n DIV m <= n [sufficient]
  proof
    exists n'. p * n DIV m <= n' /\ n' <= n [sufficient2]
    proof
      take m * n DIV m;
      n DIV m * m <= n [sufficient4] by (MP_TAC (SPECL [parse_term "n:num"; parse_term "m:num"] DIVISION) THEN ASM_MESON_TAC [LE_ADD; LE]), hyp;
      m * n DIV m <= n [sufficient3] by ONCE_REWRITE_TAC [MULT_SYM], sufficient4;
    qed by ASM_REWRITE_TAC [LE_MULT_RCANCEL], hyp, sufficient3;
  qed by MATCH_MP_TAC LE_TRANS, sufficient2;
qed by ASM_SIMP_TAC [LE_RDIV_EQ], hyp, sufficient;
|miz}));;

let DIV_LE_EXCLUSION = Miz3_inline.prove
 (`!a b c d. ~(b = 0) /\ b * c < (a + 1) * d ==> c DIV d <= a DIV b`,
  ("@binding:arith.ml:1551:4:DIV_LE_EXCLUSION:0", {miz|forall a b c d. ~(b = 0) /\ b * c < (a + 1) * d ==> c DIV d <= a DIV b
proof
  let a b c d be num;
  cases;
  suppose d = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; LT], case_hyp;
  suppose ~(d = 0) [case_hyp2];
    assume ~(b = 0) /\ b * c < (a + 1) * d [hyp];
    forall k. k <= c DIV d ==> k <= a DIV b [sufficient]
    proof
      let k be num;
      b * d * k <= b * c ==> (b * k) * d < (a + 1) * d [first] by ASM_MESON_TAC [LET_TRANS; MULT_AC], case_hyp2, hyp;
      (b * d * k <= b * c ==> (b * k) * d < (a + 1) * d)
      ==> k <= c DIV d
      ==> k <= a DIV b [second]
      proof
        (k <= c DIV d ==> b * d * k <= b * c) /\
        ((b * k) * d < (a + 1) * d ==> k <= a DIV b) [sufficient2] by (ASM_SIMP_TAC [LE_MULT_LCANCEL; LT_MULT_RCANCEL; LE_RDIV_EQ] THEN REWRITE_TAC [GSYM ADD1; LT_SUC_LE]), case_hyp2, hyp;
      qed by MATCH_MP_TAC MONO_IMP, sufficient2;
    qed by SUBGOAL_THEN (parse_term "b * d * k <= b * c ==> (b * k) * d < (a + 1) * d")
      MP_TAC, case_hyp2, hyp, first, second;
  qed by MATCH_MP_TAC
    (MESON [LE_REFL] (parse_term "(!k:num. k <= a ==> k <= b) ==> a <= b")), sufficient;
end;
|miz}));;

let DIV_EQ_EXCLUSION = Miz3_inline.prove
 (`!a b c d.
        b * c < (a + 1) * d /\ a * d < (c + 1) * b ==> (a DIV b = c DIV d)`,
  ("@binding:arith.ml:1563:4:DIV_EQ_EXCLUSION:0", {miz|forall a b c d.
    b * c < (a + 1) * d /\ a * d < (c + 1) * b ==> a DIV b = c DIV d
proof
  let a b c d be num;
  cases;
  suppose b = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; LT], case_hyp;
  suppose ~(b = 0) [case_hyp2];
    cases;
    suppose d = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [MULT_CLAUSES; LT], case_hyp3;
    suppose ~(d = 0) [case_hyp4];
    qed by ASM_MESON_TAC [MULT_SYM; LE_ANTISYM; DIV_LE_EXCLUSION], case_hyp2, case_hyp4;
  end;
end;
|miz}));;

let MULT_DIV_LE = Miz3_inline.prove
 (`!m n p. m * (n DIV p) <= (m * n) DIV p`,
  ("@binding:arith.ml:1571:4:MULT_DIV_LE:0", {miz|forall m n p. m * n DIV p <= (m * n) DIV p
proof
  let m n p be num;
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [LE_REFL; DIV_ZERO; MULT_CLAUSES], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    p * m * n DIV p <= m * (n DIV p * p + n MOD p) [sufficient3] by (REWRITE_TAC [LEFT_ADD_DISTRIB] THEN REWRITE_TAC [MULT_AC; LE_ADD]), case_hyp2;
    n = n DIV p * p + n MOD p /\ n MOD p < p ==> p * m * n DIV p <= m * n [sufficient2] by DISCH_THEN
      (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [CONJUNCT1 th]), case_hyp2, sufficient3;
    p * m * n DIV p <= m * n [sufficient] by FIRST_ASSUM
      ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP DIVISION)), case_hyp2, sufficient2;
  qed by ASM_SIMP_TAC [LE_RDIV_EQ], case_hyp2, sufficient;
end;
|miz}));;

let DIV_DIV = Miz3_inline.prove
 (`!m n p. (m DIV n) DIV p = m DIV (n * p)`,
  ("@binding:arith.ml:1581:4:DIV_DIV:0", {miz|forall m n p. m DIV n DIV p = m DIV (n * p)
proof
  let m n p be num;
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; DIV_ZERO], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    cases;
    suppose n = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [DIV_0; MULT_CLAUSES; DIV_ZERO], case_hyp3;
    suppose ~(n = 0) [case_hyp4];
      forall k. k <= m DIV n DIV p <=> k <= m DIV (n * p) [sufficient] by ASM_SIMP_TAC [LE_RDIV_EQ; MULT_EQ_0; MULT_ASSOC], case_hyp2, case_hyp4;
    qed by MATCH_MP_TAC
      (MESON [LE_ANTISYM] (parse_term "(!k. k <= m <=> k <= n) ==> m = n")), sufficient;
  end;
end;
|miz}));;

let DIV_MOD = Miz3_inline.prove
 (`!m n p. (m DIV n) MOD p = (m MOD (n * p)) DIV n`,
  ("@binding:arith.ml:1591:4:DIV_MOD:0", {miz|forall m n p. (m DIV n) MOD p = (m MOD (n * p)) DIV n
proof
  let m n p be num;
  cases;
  suppose p = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MOD_ZERO; MULT_CLAUSES], case_hyp;
  suppose ~(p = 0) [case_hyp2];
    cases;
    suppose n = 0 [case_hyp3];
    qed by ASM_REWRITE_TAC [MOD_0; MULT_CLAUSES; DIV_ZERO], case_hyp3;
    suppose ~(n = 0) [case_hyp4];
      forall k. k <= (m DIV n) MOD p <=> k <= (m MOD (n * p)) DIV n [sufficient]
      proof
        let k be num;
        exists y.
            (k <= (m DIV n) MOD p <=> y) /\ (y <=> k <= (m MOD (n * p)) DIV n) [sufficient2]
        proof
          take k + p * m DIV n DIV p <= m DIV n;
          thus k <= (m DIV n) MOD p <=> k + p * m DIV n DIV p <= m DIV n
          proof
            m DIV n = m DIV n DIV p * p + (m DIV n) MOD p /\ (m DIV n) MOD p < p
            ==> (k <= (m DIV n) MOD p <=> k + p * m DIV n DIV p <= m DIV n) [sufficient6] by (REWRITE_TAC [MULT_AC] THEN MESON_TAC [ADD_SYM; MULT_SYM; LE_ADD_RCANCEL]), case_hyp2, case_hyp4;
            (~(p = 0)
             ==> m DIV n = m DIV n DIV p * p + (m DIV n) MOD p /\
                 (m DIV n) MOD p < p)
            ==> (k <= (m DIV n) MOD p <=> k + p * m DIV n DIV p <= m DIV n) [sufficient5] by ASM_REWRITE_TAC [], case_hyp2, case_hyp4, sufficient6;
          qed by MP_TAC (SPECL [parse_term "m DIV n"; parse_term "p:num"] DIVISION), case_hyp2, case_hyp4, sufficient5;
          thus k + p * m DIV n DIV p <= m DIV n <=> k <= (m MOD (n * p)) DIV n
          proof
            m = m DIV (n * p) * n * p + m MOD (n * p) /\ m MOD (n * p) < n * p
            ==> (n * k + n * p * m DIV (n * p) <= m <=> n * k <= m MOD (n * p)) [sufficient4] by (REWRITE_TAC [MULT_AC] THEN MESON_TAC [ADD_SYM; MULT_SYM; LE_ADD_RCANCEL]), case_hyp2, case_hyp4;
            (~(n * p = 0)
             ==> m = m DIV (n * p) * n * p + m MOD (n * p) /\ m MOD (n * p) < n * p)
            ==> (k + p * m DIV n DIV p <= m DIV n <=> k <= (m MOD (n * p)) DIV n) [sufficient3] by ASM_SIMP_TAC [LE_RDIV_EQ; MULT_EQ_0; DIV_DIV; LEFT_ADD_DISTRIB], case_hyp2, case_hyp4, sufficient4;
          qed by MP_TAC (SPECL [parse_term "m:num"; parse_term "n * p:num"] DIVISION), case_hyp2, case_hyp4, sufficient3;
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient2;
    qed by MATCH_MP_TAC
      (MESON [LE_ANTISYM] (parse_term "(!k. k <= m <=> k <= n) ==> m = n")), sufficient;
  end;
end;
|miz}));;

let MOD_MULT_MOD = Miz3_inline.prove
 (`!m n p. m MOD (n * p) = n * (m DIV n) MOD p + m MOD n`,
  ("@binding:arith.ml:1605:4:MOD_MULT_MOD:0", {miz|forall m n p. m MOD (n * p) = n * (m DIV n) MOD p + m MOD n
proof
  let m n p be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO; ADD_CLAUSES], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    cases;
    suppose p = 0 [case_hyp3];
    qed by (ASM_REWRITE_TAC [MULT_CLAUSES; MOD_ZERO] THEN ASM_METIS_TAC [DIVISION; MULT_SYM]), case_hyp2, case_hyp3;
    suppose ~(p = 0) [case_hyp4];
      exists a. a + m MOD (n * p) = a + n * (m DIV n) MOD p + m MOD n [sufficient]
      proof
        take m DIV n DIV p * n * p;
        m = n * m DIV (n * p) * p + n * (m DIV n) MOD p + m MOD n [sufficient3] by (REWRITE_TAC [GSYM LEFT_ADD_DISTRIB; ADD_ASSOC; GSYM DIV_DIV] THEN REWRITE_TAC [DIVISION_SIMP]), case_hyp2, case_hyp4;
        m = m DIV (n * p) * n * p + n * (m DIV n) MOD p + m MOD n [sufficient2] by REWRITE_TAC [AC MULT_AC (parse_term "d * n * p = n * (d * p)")], sufficient3;
      qed by REWRITE_TAC [DIVISION_SIMP; DIV_DIV], sufficient2;
    qed by MATCH_MP_TAC
      (MESON [EQ_ADD_LCANCEL] (parse_term "(?a. a + x = a + y) ==> x = y")), sufficient;
  end;
end;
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
  ("@binding:arith.ml:1655:4:FORALL_LT_MOD_THM:0", {miz|forall P n.
    (forall a. a < n ==> P a) <=> n = 0 \/ (forall a. P (a MOD n)) by MESON_TAC [LT; MOD_EQ_SELF; MOD_LT_EQ];
|miz}));;

let FORALL_MOD_THM = Miz3_inline.prove
 (`!P n. ~(n = 0) ==> ((!a. P(a MOD n)) <=> (!a. a < n ==> P a))`,
  ("@binding:arith.ml:1659:4:FORALL_MOD_THM:0", {miz|forall P n.
    ~(n = 0)
    ==> ((forall a. P (a MOD n)) <=> (forall a. a < n ==> P a)) by SIMP_TAC [FORALL_LT_MOD_THM];
|miz}));;

let EXISTS_LT_MOD_THM = Miz3_inline.prove
 (`!P n. (?a. a < n /\ P a) <=> ~(n = 0) /\ ?a. P(a MOD n)`,
  ("@binding:arith.ml:1663:4:EXISTS_LT_MOD_THM:0", {miz|forall P n.
    (exists a. a < n /\ P a) <=> ~(n = 0) /\ (exists a. P (a MOD n)) by MESON_TAC [LT; MOD_EQ_SELF; MOD_LT_EQ];
|miz}));;

let EXISTS_MOD_THM = Miz3_inline.prove
 (`!P n. ~(n = 0) ==> ((?a. P(a MOD n)) <=> (?a. a < n /\ P a))`,
  ("@binding:arith.ml:1667:4:EXISTS_MOD_THM:0", {miz|forall P n.
    ~(n = 0) ==> ((exists a. P (a MOD n)) <=> (exists a. a < n /\ P a)) by SIMP_TAC [EXISTS_LT_MOD_THM];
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
P (PRE n) <=> (exists m. (n = SUC m \/ m = 0 /\ n = 0) /\ P m) by (MP_TAC
  (INST [((parse_term "\\x:num. ~P x"), (parse_term "P:num->bool"))]
     PRE_ELIM_THM) THEN MESON_TAC []);
|miz}));;

let SUB_ELIM_THM = Miz3_inline.prove
 (`P(a - b) <=> !d. a = b + d \/ a < b /\ d = 0 ==> P d`,
  ("@binding:arith.ml:1685:4:SUB_ELIM_THM:0", {miz|parameter a b be num;
parameter P be num->bool;
P (a - b) <=> (forall d. a = b + d \/ a < b /\ d = 0 ==> P d)
proof
  now [first]
    assume a < b [hyp];
    thus P (a - b) <=> (forall d. a = b + d \/ a < b /\ d = 0 ==> P d) by ASM_MESON_TAC [NOT_LT; SUB_EQ_0; LT_IMP_LE; LE_ADD], hyp;
  end;
  now [second]
    assume b <= a [hyp2];
    thus P (a - b) <=> (forall d. a = b + d \/ a < b /\ d = 0 ==> P d)
    proof
      now [sufficient]
        let e be num;
        thus P ((b + e) - b) <=>
        (forall d. b + e = b + d \/ b + e < b /\ d = 0 ==> P d) by (SIMP_TAC [ADD_SUB2; GSYM NOT_LE; LE_ADD; EQ_ADD_LCANCEL] THEN MESON_TAC []), hyp2;
      end;
    qed by FIRST_ASSUM
      ((o) (X_CHOOSE_THEN (parse_term "e:num") SUBST1_TAC)
         (REWRITE_RULE [LE_EXISTS])), hyp2, sufficient;
  end;
qed by DISJ_CASES_TAC (SPECL [parse_term "a:num"; parse_term "b:num"] LTE_CASES), first, second;
|miz}));;

let SUB_ELIM_THM' = Miz3_inline.prove
 (`P(a - b) <=> ?d. (a = b + d \/ a < b /\ d = 0) /\ P d`,
  ("@binding:arith.ml:1692:4:SUB_ELIM_THM':0", {miz|parameter a b be num;
parameter P be num->bool;
P (a - b) <=> (exists d. (a = b + d \/ a < b /\ d = 0) /\ P d) by (MP_TAC
  (INST [((parse_term "\\x:num. ~P x"), (parse_term "P:num->bool"))]
     SUB_ELIM_THM) THEN MESON_TAC []);
|miz}));;

let DIVMOD_ELIM_THM = Miz3_inline.prove
 (`P (m DIV n) (m MOD n) <=>
        !q r. n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n ==> P q r`,
  ("@binding:arith.ml:1696:4:DIVMOD_ELIM_THM:0", {miz|parameter m n be num;
parameter P be num->num->bool;
P (m DIV n) (m MOD n) <=>
(forall q r.
     n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n ==> P q r)
proof
  cases;
  suppose n = 0 [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [DIVISION_0; LT]), case_hyp;
  suppose ~(n = 0) [case_hyp2];
    P (m DIV n) (m MOD n) <=>
    (forall q r. m = q * n + r /\ r < n ==> P q r) [sufficient] by (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVISION)) THEN MESON_TAC [DIVMOD_UNIQ]), case_hyp2;
  qed by ASM_REWRITE_TAC [], case_hyp2, sufficient;
end;
|miz}));;

let DIVMOD_ELIM_THM' = Miz3_inline.prove
 (`P (m DIV n) (m MOD n) <=>
        ?q r. (n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n) /\ P q r`,
  ("@binding:arith.ml:1703:4:DIVMOD_ELIM_THM':0", {miz|parameter m n be num;
parameter P be num->num->bool;
P (m DIV n) (m MOD n) <=>
(exists q r.
     (n = 0 /\ q = 0 /\ r = m \/ m = q * n + r /\ r < n) /\ P q r) by (MP_TAC
  (INST
     [((parse_term "\\x:num y:num. ~P x y"), (parse_term "P:num->num->bool"))]
     DIVMOD_ELIM_THM) THEN MESON_TAC []);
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
  ("@binding:arith.ml:1775:4:MINIMAL:0", {miz|!P. ((exists n. P n) <=>
P ((minimal) P) /\ (forall m. m < (minimal) P ==> ~P m))
proof
  let P be num->bool;
  (exists n. P n) <=>
  P (@n. P n /\ (forall m. m < n ==> ~P m)) /\
  (forall m. m < (@n. P n /\ (forall m. m < n ==> ~P m)) ==> ~P m) [sufficient] by (CONV_TAC (RAND_CONV SELECT_CONV) THEN REWRITE_TAC [GSYM num_WOP]);
qed by REWRITE_TAC [minimal], sufficient;
|miz}));;

let MINIMAL_UNIQUE = Miz3_inline.prove
 (`!P n. P n /\ (!m. m < n ==> ~P m) ==> (minimal) P = n`,
  ("@binding:arith.ml:1780:4:MINIMAL_UNIQUE:0", {miz|forall P n. P n /\ (forall m. m < n ==> ~P m) ==> (minimal) P = n
proof
  let P be num->bool;
  let n be num;
  assume P n /\ (forall m. m < n ==> ~P m) [hyp];
  forall y. (\n. P n /\ (forall m. m < n ==> ~P m)) y <=> y = n [sufficient2] by ASM_MESON_TAC [LT_CASES], hyp;
  (@n. P n /\ (forall m. m < n ==> ~P m)) = n [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [minimal], sufficient;
|miz}));;

let LE_MINIMAL = Miz3_inline.prove
 (`!P n.
        (?r. P r) ==> (n <= (minimal) P <=> !i. P i ==> n <= i)`,
  ("@binding:arith.ml:1785:4:LE_MINIMAL:0", {miz|forall P n.
    (exists r. P r)
    ==> (n <= (minimal) P <=> (forall i. P i ==> n <= i))
proof
  let P be num->bool;
  let n be num;
qed by (GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN MESON_TAC [NOT_LE; LE_TRANS]);
|miz}));;

let MINIMAL_LE = Miz3_inline.prove
 (`!P n. (?r. P r) ==> ((minimal) P <= n <=> ?i. i <= n /\ P i)`,
  ("@binding:arith.ml:1791:4:MINIMAL_LE:0", {miz|forall P n.
    (exists r. P r)
    ==> ((minimal) P <= n <=> (exists i. i <= n /\ P i))
proof
  forall P n.
      (exists r. P r)
      ==> (~(SUC n <= (minimal) P) <=> (exists i. ~(SUC n <= i) /\ P i)) [sufficient2] by (SIMP_TAC [LE_MINIMAL] THEN MESON_TAC []);
  forall P n.
      (exists r. P r)
      ==> (~(n < (minimal) P) <=> (exists i. ~(n < i) /\ P i)) [sufficient] by REWRITE_TAC [GSYM LE_SUC_LT], sufficient2;
qed by REWRITE_TAC [GSYM NOT_LT], sufficient;
|miz}));;

let MINIMAL_UBOUND = Miz3_inline.prove
 (`!P n. P n ==> (minimal) P <= n`,
  ("@binding:arith.ml:1796:4:MINIMAL_UBOUND:0", {miz|forall P n. P n ==> (minimal) P <= n by MESON_TAC [MINIMAL; NOT_LT];
|miz}));;

let MINIMAL_LBOUND = Miz3_inline.prove
 (`!P n. (?r. P r) /\ (!m. m < n ==> ~P m) ==> n <= (minimal) P`,
  ("@binding:arith.ml:1800:4:MINIMAL_LBOUND:0", {miz|forall P n.
    (exists r. P r) /\ (forall m. m < n ==> ~P m) ==> n <= (minimal) P by (SIMP_TAC [LE_MINIMAL] THEN MESON_TAC [NOT_LT]);
|miz}));;

let MINIMAL_MONO = Miz3_inline.prove
 (`!P Q. (?n. P n) /\ (!n. P n ==> Q n) ==> (minimal) Q <= (minimal) P`,
  ("@binding:arith.ml:1804:4:MINIMAL_MONO:0", {miz|forall P Q.
    (exists n. P n) /\ (forall n. P n ==> Q n)
    ==> (minimal) Q <= (minimal) P
proof
  let P Q be num->bool;
  assume (exists n. P n) /\ (forall n. P n ==> Q n) [hyp];
  exists n. Q n [fact] by ASM_MESON_TAC [], hyp;
qed by (MATCH_MP_TAC
  (MESON [LE_TRANS; LE_REFL]
     (parse_term "(!p:num. p <= m ==> p <= n) ==> m <= n")) THEN ASM_SIMP_TAC [LE_MINIMAL]), hyp, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A common lemma for transitive relations.                                  *)
(* ------------------------------------------------------------------------- *)

let TRANSITIVE_STEPWISE_LT_EQ = Miz3_inline.prove
 (`!R. (!x y z. R x y /\ R y z ==> R x z)
         ==> ((!m n. m < n ==> R m n) <=> (!n. R n (SUC n)))`,
  ("@binding:arith.ml:1816:4:TRANSITIVE_STEPWISE_LT_EQ:0", {miz|forall R.
    (forall x y z. R x y /\ R y z ==> R x z)
    ==> ((forall m n. m < n ==> R m n) <=> (forall n. R n (SUC n)))
proof
  let R be num->num->bool;
  assume forall x y z. R x y /\ R y z ==> R x z [hyp];
  (forall m n. m < n ==> R m n) ==> (forall n. R n (SUC n)) [forward] by ASM_SIMP_TAC [LT];
  (forall n. R n (SUC n)) ==> (forall m n. m < n ==> R m n) [backward]
  proof
    assume forall n. R n (SUC n) [hyp2];
    forall m n d. n = m + SUC d ==> R m (m + SUC d) [sufficient]
    proof
      let m be num;
      forall d n. n = m + SUC d ==> R m (m + SUC d) [sufficient2]
      proof
        forall d. R m (SUC (m + d)) [sufficient3]
        proof
          R m (SUC (m + 0)) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN ASM_MESON_TAC []), hyp, hyp2;
          now [step]
            let d be num;
            assume R m (SUC (m + d)) [hyp3];
            thus R m (SUC (m + SUC d)) by (REWRITE_TAC [ADD_CLAUSES] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
          end;
        qed by INDUCT_TAC, base, step;
      qed by REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL; ADD_CLAUSES], sufficient3;
    qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
  qed by SIMP_TAC [LT_EXISTS; LEFT_IMP_EXISTS_THM], hyp, hyp2, sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let TRANSITIVE_STEPWISE_LT = Miz3_inline.prove
 (`!R. (!x y z. R x y /\ R y z ==> R x z) /\ (!n. R n (SUC n))
       ==> !m n. m < n ==> R m n`,
  ("@binding:arith.ml:1825:4:TRANSITIVE_STEPWISE_LT:0", {miz|forall R.
    (forall x y z. R x y /\ R y z ==> R x z) /\ (forall n. R n (SUC n))
    ==> (forall m n. m < n ==> R m n)
proof
  let R be num->num->bool;
  (forall x y z. R x y /\ R y z ==> R x z)
  ==> ((forall m n. m < n ==> R m n) <=> (forall n. R n (SUC n))) [sufficient] by MATCH_ACCEPT_TAC TRANSITIVE_STEPWISE_LT_EQ;
qed by MATCH_MP_TAC (TAUT (parse_term "(a ==> (c <=> b)) ==> a /\\ b ==> c")), sufficient;
|miz}));;

let TRANSITIVE_STEPWISE_LE_EQ = Miz3_inline.prove
 (`!R. (!x. R x x) /\ (!x y z. R x y /\ R y z ==> R x z)
       ==> ((!m n. m <= n ==> R m n) <=> (!n. R n (SUC n)))`,
  ("@binding:arith.ml:1832:4:TRANSITIVE_STEPWISE_LE_EQ:0", {miz|forall R.
    (forall x. R x x) /\ (forall x y z. R x y /\ R y z ==> R x z)
    ==> ((forall m n. m <= n ==> R m n) <=> (forall n. R n (SUC n)))
proof
  let R be num->num->bool;
  assume (forall x. R x x) /\ (forall x y z. R x y /\ R y z ==> R x z) [hyp];
  (forall m n. m <= n ==> R m n) ==> (forall n. R n (SUC n)) [forward] by ASM_SIMP_TAC [LE; LE_REFL];
  (forall n. R n (SUC n)) ==> (forall m n. m <= n ==> R m n) [backward]
  proof
    assume forall n. R n (SUC n) [hyp2];
    forall m n d. n = m + d ==> R m (m + d) [sufficient]
    proof
      let m be num;
      forall d n. n = m + d ==> R m (m + d) [sufficient2]
      proof
        forall d. R m (m + d) [sufficient3]
        proof
          R m (m + 0) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN ASM_MESON_TAC []), hyp, hyp2;
          now [step]
            let d be num;
            assume R m (m + d) [hyp3];
            thus R m (m + SUC d) by (REWRITE_TAC [ADD_CLAUSES] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3;
          end;
        qed by INDUCT_TAC, base, step;
      qed by REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL; ADD_CLAUSES], sufficient3;
    qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient2;
  qed by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM], hyp, hyp2, sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let TRANSITIVE_STEPWISE_LE = Miz3_inline.prove
 (`!R. (!x. R x x) /\ (!x y z. R x y /\ R y z ==> R x z) /\
       (!n. R n (SUC n))
       ==> !m n. m <= n ==> R m n`,
  ("@binding:arith.ml:1842:4:TRANSITIVE_STEPWISE_LE:0", {miz|!R. ((forall x. R x x) /\
(forall x y z. R x y /\ R y z ==> R x z) /\
(forall n. R n (SUC n))
==> (forall m n. m <= n ==> R m n))
proof
  let R be num->num->bool;
qed by (MATCH_MP_TAC
  (TAUT (parse_term "(a /\\ a' ==> (c <=> b)) ==> a /\\ a' /\\ b ==> c")) THEN MATCH_ACCEPT_TAC TRANSITIVE_STEPWISE_LE_EQ);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A couple of forms of Dependent Choice.                                    *)
(* ------------------------------------------------------------------------- *)

let DEPENDENT_CHOICE_FIXED = Miz3_inline.prove
 (`!P R a:A.
        P 0 a /\ (!n x. P n x ==> ?y. P (SUC n) y /\ R n x y)
        ==> ?f. f 0 = a /\ (!n. P n (f n)) /\ (!n. R n (f n) (f(SUC n)))`,
  ("@binding:arith.ml:1854:4:DEPENDENT_CHOICE_FIXED:0", {miz|!(P:num->A->bool) R a. (P 0 a /\ (forall n x. P n x ==> (exists y. P (SUC n) y /\ R n x y))
==> (exists f.
         f 0 = a /\
         (forall n. P n (f n)) /\
         (forall n. R n (f n) (f (SUC n)))))
proof
  let P be num->A->bool;
  let R be num->A->A->bool;
  let a be A;
  assume P 0 a /\ (forall n x. P n x ==> (exists y. P (SUC n) y /\ R n x y)) [hyp];
  (exists f.
       f 0 = a /\
       (forall n. f (SUC n) = (@y. P (SUC n) y /\ R n (f n) y)))
  ==> (exists f.
           f 0 = a /\
           (forall n. P n (f n)) /\
           (forall n. R n (f n) (f (SUC n)))) [sufficient]
  proof
    forall f.
        f 0 = a /\ (forall n. f (SUC n) = (@y. P (SUC n) y /\ R n (f n) y))
        ==> f 0 = a /\
            (forall n. P n (f n)) /\
            (forall n. R n (f n) (f (SUC n))) [sufficient2]
    proof
      let f be num->A;
      assume f 0 = a /\ (forall n. f (SUC n) = (@y. P (SUC n) y /\ R n (f n) y)) [hyp2];
      (forall n. P n (f n)) /\
      (forall n. R n (f n) (@y. P (SUC n) y /\ R n (f n) y)) [sufficient3]
      proof
        (P 0 (f 0) /\ (forall n. P (SUC n) (f (SUC n)))) /\
        (forall n. R n (f n) (@y. P (SUC n) y /\ R n (f n) y)) [sufficient4]
        proof
          forall n.
              P (SUC n) (@y. P (SUC n) y /\ R n (f n) y) /\
              R n (f n) (@y. P (SUC n) y /\ R n (f n) y) [sufficient5]
          proof
            P (SUC 0) (@y. P (SUC 0) y /\ R 0 (f 0) y) /\
            R 0 (f 0) (@y. P (SUC 0) y /\ R 0 (f 0) y) [base] by ASM_MESON_TAC [], hyp, hyp2;
            now [step]
              let n be num;
              assume P (SUC n) (@y. P (SUC n) y /\ R n (f n) y) /\
              R n (f n) (@y. P (SUC n) y /\ R n (f n) y) [hyp3];
              thus P (SUC (SUC n)) (@y. P (SUC (SUC n)) y /\ R (SUC n) (f (SUC n)) y) /\
              R (SUC n) (f (SUC n))
              (@y. P (SUC (SUC n)) y /\ R (SUC n) (f (SUC n)) y) by ASM_MESON_TAC [], hyp, hyp2, hyp3;
            end;
          qed by INDUCT_TAC, base, step;
        qed by ASM_REWRITE_TAC [AND_FORALL_THM], hyp, hyp2, sufficient5;
      qed by GEN_REWRITE_TAC LAND_CONV
        [MESON [num_CASES] (parse_term "(!n. P n) <=> P 0 /\\ !n. P(SUC n)")], hyp, hyp2, sufficient4;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient2;
qed by (o) MP_TAC (prove_recursive_functions_exist num_RECURSION)
  (parse_term
     "f 0 = (a:A) /\\ (!n. f(SUC n) = @y. P (SUC n) y /\\ R n (f n) y)"), hyp, sufficient;
|miz}));;

let DEPENDENT_CHOICE = Miz3_inline.prove
 (`!P R:num->A->A->bool.
        (?a. P 0 a) /\ (!n x. P n x ==> ?y. P (SUC n) y /\ R n x y)
        ==> ?f. (!n. P n (f n)) /\ (!n. R n (f n) (f(SUC n)))`,
  ("@binding:arith.ml:1866:4:DEPENDENT_CHOICE:0", {miz|!(P:num->A->bool) R. ((exists a. P 0 a) /\
(forall n x. P n x ==> (exists y. P (SUC n) y /\ R n x y))
==> (exists f.
         (forall n. P n (f n)) /\ (forall n. R n (f n) (f (SUC n))))) by MESON_TAC [DEPENDENT_CHOICE_FIXED];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conversion that elimimates every occurrence of `NUMERAL`, `BIT0`,         *)
(* `BIT1`, `_0` that is not part of a well-formed numeral.                   *)
(* ------------------------------------------------------------------------- *)

let BITS_ELIM_CONV : conv =
  let NUMERAL_pth = Miz3_inline.prove(`m = n <=> NUMERAL m = n`,("@binding:arith.ml:1878:20:__miz3_local_74329:0", {miz|parameter m n be num;
m = n <=> NUMERAL m = n by REWRITE_TAC [NUMERAL];
|miz}))
  and ZERO_pth = GSYM (REWRITE_CONV[NUMERAL] `0`)
  and BIT0_pth,BIT1_pth = CONJ_PAIR
   (Miz3_inline.prove(`(m = n <=> BIT0 m = 2 * n) /\
           (m = n <=> BIT1 m = 2 * n + 1)`,
    ("@binding:arith.ml:1881:3:__miz3_local_74472:0", {miz|parameter m n be num;
(m = n <=> BIT0 m = 2 * n) /\ (m = n <=> BIT1 m = 2 * n + 1)
proof
  thus m = n <=> BIT0 m = 2 * n
  proof
    m = n <=> 2 * m = 2 * n [sufficient4] by REWRITE_TAC [EQ_MULT_LCANCEL; TWO; NOT_SUC];
    m = n <=> m + m = 2 * n [sufficient3] by REWRITE_TAC [ADD1; EQ_ADD_RCANCEL; GSYM MULT_2], sufficient4;
  qed by GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [BIT0; BIT1], sufficient3;
  thus m = n <=> BIT1 m = 2 * n + 1
  proof
    m = n <=> 2 * m = 2 * n [sufficient2] by REWRITE_TAC [EQ_MULT_LCANCEL; TWO; NOT_SUC];
    m = n <=> SUC (m + m) = 2 * n + 1 [sufficient] by REWRITE_TAC [ADD1; EQ_ADD_RCANCEL; GSYM MULT_2], sufficient2;
  qed by GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [BIT0; BIT1], sufficient;
end;
|miz})))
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

(* ========================================================================= *)
(* Inductive (or free recursive) types.                                      *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "grobner.ml";;

(* ------------------------------------------------------------------------- *)
(* Abstract left inverses for binary injections (we could construct them...) *)
(* ------------------------------------------------------------------------- *)

let INJ_INVERSE2 = Miz3_inline.prove
 (`!P:A->B->C.
    (!x1 y1 x2 y2. (P x1 y1 = P x2 y2) <=> (x1 = x2) /\ (y1 = y2))
    ==> ?X Y. !x y. (X(P x y) = x) /\ (Y(P x y) = y)`,
  ("@binding:ind_types.ml:16:4:INJ_INVERSE2:0", {miz|!(P:A->B->C).
    (!(x1:A) (y1:B) (x2:A) (y2:B).
         ((P:A->B->C) (x1:A) (y1:B) = (P:A->B->C) (x2:A) (y2:B)) =
         ((x1:A) = (x2:A) /\ (y1:B) = (y2:B)))
    ==> (?(X:C->A) (Y:C->B).
             !(x:A) (y:B).
                 (X:C->A) ((P:A->B->C) (x:A) (y:B)) = (x:A) /\
                 (Y:C->B) ((P:A->B->C) (x:A) (y:B)) = (y:B)) [1]
proof
  let P be A->B->C;
  assume !(x1:A) (y1:B) (x2:A) (y2:B).
             ((P:A->B->C) (x1:A) (y1:B) = (P:A->B->C) (x2:A) (y2:B)) =
             ((x1:A) = (x2:A) /\ (y1:B) = (y2:B)) [2];
  !(x:A) (y:B).
      (\(z:C). @(x':A). ?(y':B). (P:A->B->C) (x':A) (y':B) = (z:C))
      ((P:A->B->C) (x:A) (y:B)) =
      (x:A) /\
      (\(z:C). @(y':B). ?(x':A). (P:A->B->C) (x':A) (y':B) = (z:C))
      ((P:A->B->C) (x:A) (y:B)) =
      (y:B) [3]
  proof
    let x be A;
    let y be B;
    !(y':A).
        (\(x':A). ?(y'':B). (x':A) = (x:A) /\ (y'':B) = (y:B)) (y':A) =
        (y':A) =
        (x:A) [4]
    proof
      let y' be A;
      (?(y'':B). (y':A) = (x:A) /\ (y'':B) = (y:B)) ==> (y':A) = (x:A) [5]
        by MIZ3_HOL_CONTEXT [""] (STRIP_TAC),2;
      (y':A) = (x:A) ==> (?(y'':B). (y':A) = (x:A) /\ (y'':B) = (y:B)) [6]
      proof
        assume (y':A) = (x:A) [7];
        (y:B) = (y:B) [8] by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),2,7;
        ?(y':B). (y':B) = (y:B) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (W ((o) ((o) ((o) ((o) EXISTS_TAC rand) snd) dest_exists) snd)),2,7,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,7,9;
      (?(y'':B). (y':A) = (x:A) /\ (y'':B) = (y:B)) = (y':A) = (x:A) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC),2,10;
    !(y':A).
        (\(x':A). ?(y'':B). (x':A) = (x:A) /\ (y'':B) = (y:B)) (y':A) =
        (y':A) =
        (x:A) [11] by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),2,4;
    (@(x':A). ?(y':B). (x':A) = (x:A) /\ (y':B) = (y:B)) = (x:A) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SELECT_UNIQUE),2,11;
    !(y':B).
        (\(y'':B). ?(x':A). (x':A) = (x:A) /\ (y'':B) = (y:B)) (y':B) =
        (y':B) =
        (y:B) [13]
    proof
      let y' be B;
      (?(x':A). (x':A) = (x:A) /\ (y':B) = (y:B)) ==> (y':B) = (y:B) [14]
        by MIZ3_HOL_CONTEXT [""] (STRIP_TAC),2;
      (y':B) = (y:B) ==> (?(x':A). (x':A) = (x:A) /\ (y':B) = (y:B)) [15]
      proof
        assume (y':B) = (y:B) [16];
        (x:A) = (x:A) [17] by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),2,16;
        ?(x':A). (x':A) = (x:A) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (W ((o) ((o) ((o) ((o) EXISTS_TAC rand) snd) dest_exists) snd)),2,16,17;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,16,18;
      (?(x':A). (x':A) = (x:A) /\ (y':B) = (y:B)) = (y':B) = (y:B) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,14,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC),2,19;
    (@(y':B). ?(x':A). (x':A) = (x:A) /\ (y':B) = (y:B)) = (y:B) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SELECT_UNIQUE),2,13;
    (@(x':A). ?(y':B). (x':A) = (x:A) /\ (y':B) = (y:B)) = (x:A) /\
    (@(y':B). ?(x':A). (x':A) = (x:A) /\ (y':B) = (y:B)) = (y:B) [21]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,12,20;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BETA_THM]),2,21;
  ?(Y:C->B).
      !(x:A) (y:B).
          (\(z:C). @(x':A). ?(y':B). (P:A->B->C) (x':A) (y':B) = (z:C))
          ((P:A->B->C) (x:A) (y:B)) =
          (x:A) /\
          (Y:C->B) ((P:A->B->C) (x:A) (y:B)) = (y:B) [22]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\z:C. @y:B. ?x:A. P x y = z")),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\z:C. @x:A. ?y:B. P x y = z")),2,22;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Define an injective pairing function on ":num".                           *)
(* ------------------------------------------------------------------------- *)

let NUMPAIR = new_definition
  `NUMPAIR x y = (2 EXP x) * (2 * y + 1)`;;

let NUMPAIR_INJ_LEMMA = Miz3_inline.prove
 (`!x1 y1 x2 y2. (NUMPAIR x1 y1 = NUMPAIR x2 y2) ==> (x1 = x2)`,
  ("@binding:ind_types.ml:35:4:NUMPAIR_INJ_LEMMA:0", {miz|!(x1:num) (y1:num) (x2:num) (y2:num).
    (NUMPAIR:num->num->num) (x1:num) (y1:num) =
    (NUMPAIR:num->num->num) (x2:num) (y2:num)
    ==> (x1:num) = (x2:num) [1]
proof
  !(y1:num) (y2:num).
      2 EXP 0 * (2 * (y1:num) + 1) = 2 EXP 0 * (2 * (y2:num) + 1)
      ==> 0 = 0 [2]
  proof
    let y1 y2 be num;
  qed by ASM_REWRITE_TAC
  [EXP;
  GSYM MULT_ASSOC;
  ARITH;
  EQ_MULT_LCANCEL;
  NOT_SUC;
  GSYM NOT_SUC;
  SUC_INJ];
  !(y1:num) (y2:num) (x2:num).
      (!(y2':num).
           2 EXP 0 * (2 * (y1:num) + 1) =
           2 EXP (x2:num) * (2 * (y2':num) + 1)
           ==> 0 = (x2:num))
      ==> 2 EXP 0 * (2 * (y1:num) + 1) =
          2 EXP (SUC:num->num) (x2:num) * (2 * (y2:num) + 1)
      ==> 0 = (SUC:num->num) (x2:num) [3]
  proof
    let y1 y2 x2 be num;
    assume !(y2:num).
               2 EXP 0 * (2 * (y1:num) + 1) =
               2 EXP (x2:num) * (2 * (y2:num) + 1)
               ==> 0 = (x2:num) [4];
    (EVEN:num->bool) (1 * (2 * (y1:num) + 1)) =
    (EVEN:num->bool) (2 * 2 EXP (x2:num) * (2 * (y2:num) + 1))
    ==> (F:bool) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EVEN_MULT; EVEN_ADD; ARITH]),4;
    ~(1 * (2 * (y1:num) + 1) = 2 * 2 EXP (x2:num) * (2 * (y2:num) + 1)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "EVEN")))),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [EXP;
  GSYM MULT_ASSOC;
  ARITH;
  EQ_MULT_LCANCEL;
  NOT_SUC;
  GSYM NOT_SUC;
  SUC_INJ]),4,6;
  !(y1:num) (y2:num) (x1:num).
      (!(y1':num) (x2:num) (y2':num).
           2 EXP (x1:num) * (2 * (y1':num) + 1) =
           2 EXP (x2:num) * (2 * (y2':num) + 1)
           ==> (x1:num) = (x2:num))
      ==> 2 EXP (SUC:num->num) (x1:num) * (2 * (y1:num) + 1) =
          2 EXP 0 * (2 * (y2:num) + 1)
      ==> (SUC:num->num) (x1:num) = 0 [7]
  proof
    let y1 y2 x1 be num;
    assume !(y1:num) (x2:num) (y2:num).
               2 EXP (x1:num) * (2 * (y1:num) + 1) =
               2 EXP (x2:num) * (2 * (y2:num) + 1)
               ==> (x1:num) = (x2:num) [8];
    (EVEN:num->bool) (2 * 2 EXP (x1:num) * (2 * (y1:num) + 1)) =
    (EVEN:num->bool) (1 * (2 * (y2:num) + 1))
    ==> (F:bool) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EVEN_MULT; EVEN_ADD; ARITH]),8;
    ~(2 * 2 EXP (x1:num) * (2 * (y1:num) + 1) = 1 * (2 * (y2:num) + 1)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "EVEN")))),8,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [EXP;
  GSYM MULT_ASSOC;
  ARITH;
  EQ_MULT_LCANCEL;
  NOT_SUC;
  GSYM NOT_SUC;
  SUC_INJ]),8,10;
  !(y1:num) (y2:num) (x1:num) (x2:num).
      (!(y2':num).
           2 EXP (SUC:num->num) (x1:num) * (2 * (y1:num) + 1) =
           2 EXP (x2:num) * (2 * (y2':num) + 1)
           ==> (SUC:num->num) (x1:num) = (x2:num))
      ==> (!(y1':num) (x2':num) (y2':num).
               2 EXP (x1:num) * (2 * (y1':num) + 1) =
               2 EXP (x2':num) * (2 * (y2':num) + 1)
               ==> (x1:num) = (x2':num))
      ==> 2 EXP (SUC:num->num) (x1:num) * (2 * (y1:num) + 1) =
          2 EXP (SUC:num->num) (x2:num) * (2 * (y2:num) + 1)
      ==> (SUC:num->num) (x1:num) = (SUC:num->num) (x2:num) [11]
  proof
    let y1 y2 x1 x2 be num;
    assume !(y2:num).
               2 EXP (SUC:num->num) (x1:num) * (2 * (y1:num) + 1) =
               2 EXP (x2:num) * (2 * (y2:num) + 1)
               ==> (SUC:num->num) (x1:num) = (x2:num) [12];
    assume !(y1:num) (x2:num) (y2:num).
               2 EXP (x1:num) * (2 * (y1:num) + 1) =
               2 EXP (x2:num) * (2 * (y2:num) + 1)
               ==> (x1:num) = (x2:num) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [EXP;
  GSYM MULT_ASSOC;
  ARITH;
  EQ_MULT_LCANCEL;
  NOT_SUC;
  GSYM NOT_SUC;
  SUC_INJ]),13,12;
  !(x1:num) (y1:num) (x2:num) (y2:num).
      2 EXP (x1:num) * (2 * (y1:num) + 1) =
      2 EXP (x2:num) * (2 * (y2:num) + 1)
      ==> (x1:num) = (x2:num) [14]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT (then_ INDUCT_TAC GEN_TAC)),2,3,7,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMPAIR]),14;
|miz}));;

let NUMPAIR_INJ = Miz3_inline.prove
 (`!x1 y1 x2 y2. (NUMPAIR x1 y1 = NUMPAIR x2 y2) <=> (x1 = x2) /\ (y1 = y2)`,
  ("@binding:ind_types.ml:43:4:NUMPAIR_INJ:0", {miz|!(x1:num) (y1:num) (x2:num) (y2:num).
    ((NUMPAIR:num->num->num) (x1:num) (y1:num) =
     (NUMPAIR:num->num->num) (x2:num) (y2:num)) =
    ((x1:num) = (x2:num) /\ (y1:num) = (y2:num)) [1]
proof
  !(x1:num) (x2:num) (y1:num) (y2:num).
      ((NUMPAIR:num->num->num) (x1:num) (y1:num) =
       (NUMPAIR:num->num->num) (x2:num) (y2:num)) =
      ((x1:num) = (x2:num) /\ (y1:num) = (y2:num)) [2]
  proof
    let x1 x2 y1 y2 be num;
    (NUMPAIR:num->num->num) (x1:num) (y1:num) =
    (NUMPAIR:num->num->num) (x2:num) (y2:num)
    ==> (x1:num) = (x2:num) /\ (y1:num) = (y2:num) [3]
    proof
      assume (NUMPAIR:num->num->num) (x1:num) (y1:num) =
             (NUMPAIR:num->num->num) (x2:num) (y2:num) [4];
      (NUMPAIR:num->num->num) (x2:num) (y1:num) =
      (NUMPAIR:num->num->num) (x2:num) (y2:num)
      ==> (x2:num) = (x2:num) /\ (y1:num) = (y2:num) [5]
      proof
        assume (NUMPAIR:num->num->num) (x2:num) (y1:num) =
               (NUMPAIR:num->num->num) (x2:num) (y2:num) [6];
        2 EXP (x2:num) * (2 * (y1:num) + 1) =
        2 EXP (x2:num) * (2 * (y2:num) + 1)
        ==> (y1:num) = (y2:num) [7]
          by REWRITE_TAC [EQ_MULT_LCANCEL; EQ_ADD_RCANCEL; EXP_EQ_0; ARITH];
        (NUMPAIR:num->num->num) (x2:num) (y1:num) =
        (NUMPAIR:num->num->num) (x2:num) (y2:num)
        ==> (x2:num) = (x2:num) /\ (y1:num) = (y2:num) [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMPAIR]),7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,8;
      (x1:num) = (x2:num) /\ (y1:num) = (y2:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) SUBST_ALL_TAC (MATCH_MP NUMPAIR_INJ_LEMMA))),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
    (x1:num) = (x2:num) /\ (y1:num) = (y2:num)
    ==> (NUMPAIR:num->num->num) (x1:num) (y1:num) =
        (NUMPAIR:num->num->num) (x2:num) (y2:num) [10]
    proof
      assume (x1:num) = (x2:num) /\ (y1:num) = (y2:num) [11];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),11;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NUMPAIR_DEST = new_specification
  ["NUMFST"; "NUMSND"]
  (MATCH_MP INJ_INVERSE2 NUMPAIR_INJ);;

(* ------------------------------------------------------------------------- *)
(* Also, an injective map bool->num->num (even easier!)                      *)
(* ------------------------------------------------------------------------- *)

let NUMSUM = new_definition
  `NUMSUM b x = if b then SUC(2 * x) else 2 * x`;;

let NUMSUM_INJ = Miz3_inline.prove
 (`!b1 x1 b2 x2. (NUMSUM b1 x1 = NUMSUM b2 x2) <=> (b1 = b2) /\ (x1 = x2)`,
  ("@binding:ind_types.ml:61:4:NUMSUM_INJ:0", {miz|!(b1:bool) (x1:num) (b2:bool) (x2:num).
    ((NUMSUM:bool->num->num) (b1:bool) (x1:num) =
     (NUMSUM:bool->num->num) (b2:bool) (x2:num)) =
    ((b1:bool) = (b2:bool) /\ (x1:num) = (x2:num)) [1]
proof
  !(b1:bool) (b2:bool) (x1:num) (x2:num).
      ((NUMSUM:bool->num->num) (b1:bool) (x1:num) =
       (NUMSUM:bool->num->num) (b2:bool) (x2:num)) =
      ((b1:bool) = (b2:bool) /\ (x1:num) = (x2:num)) [2]
  proof
    let b1 b2 be bool;
    let x1 x2 be num;
    (NUMSUM:bool->num->num) (b1:bool) (x1:num) =
    (NUMSUM:bool->num->num) (b2:bool) (x2:num)
    ==> (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num) [3]
    proof
      assume (NUMSUM:bool->num->num) (b1:bool) (x1:num) =
             (NUMSUM:bool->num->num) (b2:bool) (x2:num) [4];
      (b2:bool)
      ==> (b1:bool)
      ==> (EVEN:num->bool) ((SUC:num->num) (2 * (x1:num))) =
          (EVEN:num->bool) ((SUC:num->num) (2 * (x2:num)))
      ==> (SUC:num->num) (2 * (x1:num)) = (SUC:num->num) (2 * (x2:num))
      ==> (T:bool) = (T:bool) /\ (x1:num) = (x2:num) [5]
      proof
        assume (b2:bool) [6];
        assume (b1:bool) [7];
        (SUC:num->num) (2 * (x1:num)) = (SUC:num->num) (2 * (x2:num))
        ==> (x1:num) = (x2:num) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUC_INJ; EQ_MULT_LCANCEL; ARITH]),7,6;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EVEN; EVEN_DOUBLE]),7,6,8;
      ~(b2:bool)
      ==> (b1:bool)
      ==> (EVEN:num->bool) ((SUC:num->num) (2 * (x1:num))) =
          (EVEN:num->bool) (2 * (x2:num))
      ==> (SUC:num->num) (2 * (x1:num)) = 2 * (x2:num)
      ==> (T:bool) = (F:bool) /\ (x1:num) = (x2:num) [9]
      proof
        assume ~(b2:bool) [10];
        assume (b1:bool) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EVEN; EVEN_DOUBLE]),11,10;
      (b2:bool)
      ==> ~(b1:bool)
      ==> (EVEN:num->bool) (2 * (x1:num)) =
          (EVEN:num->bool) ((SUC:num->num) (2 * (x2:num)))
      ==> 2 * (x1:num) = (SUC:num->num) (2 * (x2:num))
      ==> (F:bool) = (T:bool) /\ (x1:num) = (x2:num) [12]
      proof
        assume (b2:bool) [13];
        assume ~(b1:bool) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EVEN; EVEN_DOUBLE]),14,13;
      ~(b2:bool)
      ==> ~(b1:bool)
      ==> (EVEN:num->bool) (2 * (x1:num)) =
          (EVEN:num->bool) (2 * (x2:num))
      ==> 2 * (x1:num) = 2 * (x2:num)
      ==> (F:bool) = (F:bool) /\ (x1:num) = (x2:num) [15]
      proof
        assume ~(b2:bool) [16];
        assume ~(b1:bool) [17];
        2 * (x1:num) = 2 * (x2:num) ==> (x1:num) = (x2:num) [18]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUC_INJ; EQ_MULT_LCANCEL; ARITH]),17,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EVEN; EVEN_DOUBLE]),17,16,18;
      (EVEN:num->bool)
      (if (b1:bool)
       then (SUC:num->num) (2 * (x1:num))
       else 2 * (x1:num)) =
      (EVEN:num->bool)
      (if (b2:bool)
       then (SUC:num->num) (2 * (x2:num))
       else 2 * (x2:num))
      ==> (if (b1:bool)
           then (SUC:num->num) (2 * (x1:num))
           else 2 * (x1:num)) =
          (if (b2:bool)
           then (SUC:num->num) (2 * (x2:num))
           else 2 * (x2:num))
      ==> (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num) [19]
        by MIZ3_HOL_BRANCHES [] 4 (REPEAT COND_CASES_TAC),5,9,12,15;
      (if (b1:bool)
       then (SUC:num->num) (2 * (x1:num))
       else 2 * (x1:num)) =
      (if (b2:bool)
       then (SUC:num->num) (2 * (x2:num))
       else 2 * (x2:num))
      ==> (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num) [20]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th -> then_ (MP_TAC th) (MP_TAC (AP_TERM (parse_term "EVEN") th)))),19;
      (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [NUMSUM]))),4,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,21;
    (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num)
    ==> (NUMSUM:bool->num->num) (b1:bool) (x1:num) =
        (NUMSUM:bool->num->num) (b2:bool) (x2:num) [22]
    proof
      assume (b1:bool) = (b2:bool) /\ (x1:num) = (x2:num) [23];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),23;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let NUMSUM_DEST = new_specification
  ["NUMLEFT"; "NUMRIGHT"]
  (MATCH_MP INJ_INVERSE2 NUMSUM_INJ);;

(* ------------------------------------------------------------------------- *)
(* Injection num->Z, where Z == num->A->bool.                                *)
(* ------------------------------------------------------------------------- *)

let INJN = new_definition
 `INJN (m:num) = \(n:num) (a:A). n = m`;;

let INJN_INJ = Miz3_inline.prove
 (`!n1 n2. (INJN n1 :num->A->bool = INJN n2) <=> (n1 = n2)`,
  ("@binding:ind_types.ml:80:4:INJN_INJ:0", {miz|!(n1:num) (n2:num).
    ((INJN:num->num->A->bool) (n1:num) =
     (INJN:num->num->A->bool) (n2:num)) =
    (n1:num) =
    (n2:num) [1]
proof
  let n1 n2 be num;
  (INJN:num->num->A->bool) (n1:num) = (INJN:num->num->A->bool) (n2:num)
  ==> (n1:num) = (n2:num) [2]
  proof
    assume (INJN:num->num->A->bool) (n1:num) =
           (INJN:num->num->A->bool) (n2:num) [3];
    !(a:A).
        (\(n:num) (a':A). (n:num) = (n1:num)) (n1:num) (a:A) =
        (\(n:num) (a':A). (n:num) = (n2:num)) (n1:num) (a:A)
        ==> (n1:num) = (n2:num) [4]
    proof
      let a be A;
    qed by REWRITE_TAC [BETA_THM];
    (\(n:num) (a:A). (n:num) = (n1:num)) (n1:num) =
    (\(n:num) (a:A). (n:num) = (n2:num)) (n1:num)
    ==> (n1:num) = (n2:num) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "a:A")))),4;
    (n1:num) = (n2:num) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) ((o) MP_TAC (C AP_THM (parse_term "n1:num"))) (REWRITE_RULE [INJN]))),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,6;
  (n1:num) = (n2:num)
  ==> (INJN:num->num->A->bool) (n1:num) =
      (INJN:num->num->A->bool) (n2:num) [7]
  proof
    assume (n1:num) = (n2:num) [8];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),8;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection A->Z, where Z == num->A->bool.                                  *)
(* ------------------------------------------------------------------------- *)

let INJA = new_definition
 `INJA (a:A) = \(n:num) b. b = a`;;

let INJA_INJ = Miz3_inline.prove
 (`!a1 a2. (INJA a1 = INJA a2) <=> (a1:A = a2)`,
  ("@binding:ind_types.ml:93:4:INJA_INJ:0", {miz|!(a1:A) (a2:A).
    ((INJA:A->num->A->bool) (a1:A) = (INJA:A->num->A->bool) (a2:A)) =
    (a1:A) =
    (a2:A) [1]
proof
  let a1 a2 be A;
  ((a1:A) = (a1:A)) = (a1:A) = (a2:A) ==> (a1:A) = (a2:A) [2]
    by REWRITE_TAC [];
  (!(x:A). ((x:A) = (a1:A)) = (x:A) = (a2:A)) ==> (a1:A) = (a2:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a1:A")))),2;
  !(x:A). ((x:A) = (a2:A)) = (x:A) = (a2:A) [4] by REWRITE_TAC [];
  (a1:A) = (a2:A) ==> (!(x:A). ((x:A) = (a1:A)) = (x:A) = (a2:A)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),4;
  (!(x:A). ((x:A) = (a1:A)) = (x:A) = (a2:A)) = (a1:A) = (a2:A) [6]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INJA; FUN_EQ_THM]),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection (num->Z)->Z, where Z == num->A->bool.                           *)
(* ------------------------------------------------------------------------- *)

let INJF = new_definition
  `INJF (f:num->(num->A->bool)) = \n. f (NUMFST n) (NUMSND n)`;;

let INJF_INJ = Miz3_inline.prove
 (`!f1 f2. (INJF f1 :num->A->bool = INJF f2) <=> (f1 = f2)`,
  ("@binding:ind_types.ml:106:4:INJF_INJ:0", {miz|!(f1:num->num->A->bool) (f2:num->num->A->bool).
    ((INJF:(num->num->A->bool)->num->A->bool) (f1:num->num->A->bool) =
     (INJF:(num->num->A->bool)->num->A->bool) (f2:num->num->A->bool)) =
    (f1:num->num->A->bool) =
    (f2:num->num->A->bool) [1]
proof
  let f1 f2 be num->num->A->bool;
  (INJF:(num->num->A->bool)->num->A->bool) (f1:num->num->A->bool) =
  (INJF:(num->num->A->bool)->num->A->bool) (f2:num->num->A->bool)
  ==> (f1:num->num->A->bool) = (f2:num->num->A->bool) [2]
  proof
    assume (INJF:(num->num->A->bool)->num->A->bool)
           (f1:num->num->A->bool) =
           (INJF:(num->num->A->bool)->num->A->bool)
           (f2:num->num->A->bool) [3];
    !(n:num) (m:num) (a:A).
        (f1:num->num->A->bool) (n:num) (m:num) (a:A) =
        (f2:num->num->A->bool) (n:num) (m:num) (a:A) [4]
    proof
      let n m be num;
      let a be A;
      (\(n':num).
           (f1:num->num->A->bool) ((NUMFST:num->num) (n':num))
           ((NUMSND:num->num) (n':num)))
      ((NUMPAIR:num->num->num) (n:num) (m:num))
      (a:A) =
      (\(n':num).
           (f2:num->num->A->bool) ((NUMFST:num->num) (n':num))
           ((NUMSND:num->num) (n':num)))
      ((NUMPAIR:num->num->num) (n:num) (m:num))
      (a:A)
      ==> (f1:num->num->A->bool) (n:num) (m:num) (a:A) =
          (f2:num->num->A->bool) (n:num) (m:num) (a:A) [5]
        by REWRITE_TAC [NUMPAIR_DEST];
      (\(n':num).
           (f1:num->num->A->bool) ((NUMFST:num->num) (n':num))
           ((NUMSND:num->num) (n':num))) =
      (\(n':num).
           (f2:num->num->A->bool) ((NUMFST:num->num) (n':num))
           ((NUMSND:num->num) (n':num)))
      ==> (f1:num->num->A->bool) (n:num) (m:num) (a:A) =
          (f2:num->num->A->bool) (n:num) (m:num) (a:A) [6] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "a:A")))
     (C AP_THM (parse_term "NUMPAIR n m")))),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [INJF]))),3,6;
    !(x:num) (x':num) (x'':A).
        (f1:num->num->A->bool) (x:num) (x':num) (x'':A) =
        (f2:num->num->A->bool) (x:num) (x':num) (x'':A) [7] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "n:num"; parse_term "m:num"; parse_term "a:A"]),3,4;
    (f1:num->num->A->bool) = (f2:num->num->A->bool) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,8;
  (f1:num->num->A->bool) = (f2:num->num->A->bool)
  ==> (INJF:(num->num->A->bool)->num->A->bool) (f1:num->num->A->bool) =
      (INJF:(num->num->A->bool)->num->A->bool) (f2:num->num->A->bool) [9]
  proof
    assume (f1:num->num->A->bool) = (f2:num->num->A->bool) [10];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),10;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Injection Z->Z->Z, where Z == num->A->bool.                               *)
(* ------------------------------------------------------------------------- *)

let INJP = new_definition
  `INJP f1 f2:num->A->bool =
        \n a. if NUMLEFT n then f1 (NUMRIGHT n) a else f2 (NUMRIGHT n) a`;;

let INJP_INJ = Miz3_inline.prove
 (`!(f1:num->A->bool) f1' f2 f2'.
        (INJP f1 f2 = INJP f1' f2') <=> (f1 = f1') /\ (f2 = f2')`,
  ("@binding:ind_types.ml:123:4:INJP_INJ:0", {miz|!(f1:num->A->bool) (f1':num->A->bool) (f2:num->A->bool) 
    (f2':num->A->bool).
    ((INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
     (f1:num->A->bool)
     (f2:num->A->bool) =
     (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
     (f1':num->A->bool)
     (f2':num->A->bool)) =
    ((f1:num->A->bool) = (f1':num->A->bool) /\
     (f2:num->A->bool) = (f2':num->A->bool)) [1]
proof
  let f1 f1' f2 f2' be num->A->bool;
  (INJP:(num->A->bool)->(num->A->bool)->num->A->bool) (f1:num->A->bool)
  (f2:num->A->bool) =
  (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
  (f1':num->A->bool)
  (f2':num->A->bool)
  ==> (f1:num->A->bool) = (f1':num->A->bool) /\
      (f2:num->A->bool) = (f2':num->A->bool) [2]
  proof
    assume (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
           (f1:num->A->bool)
           (f2:num->A->bool) =
           (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
           (f1':num->A->bool)
           (f2':num->A->bool) [3];
    !(n:num).
        (f1:num->A->bool) (n:num) = (f1':num->A->bool) (n:num) /\
        (f2:num->A->bool) (n:num) = (f2':num->A->bool) (n:num) [4]
    proof
      let n be num;
      (\(n':num) (a:A).
           if (NUMLEFT:num->bool) (n':num)
           then (f1:num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A)
           else (f2:num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A))
      ((NUMSUM:bool->num->num) (F:bool) (n:num)) =
      (\(n':num) (a:A).
           if (NUMLEFT:num->bool) (n':num)
           then (f1':num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A)
           else (f2':num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A))
      ((NUMSUM:bool->num->num) (F:bool) (n:num))
      ==> (\(n':num) (a:A).
               if (NUMLEFT:num->bool) (n':num)
               then (f1:num->A->bool) ((NUMRIGHT:num->num) (n':num))
                    (a:A)
               else (f2:num->A->bool) ((NUMRIGHT:num->num) (n':num))
                    (a:A))
          ((NUMSUM:bool->num->num) (T:bool) (n:num)) =
          (\(n':num) (a:A).
               if (NUMLEFT:num->bool) (n':num)
               then (f1':num->A->bool) ((NUMRIGHT:num->num) (n':num))
                    (a:A)
               else (f2':num->A->bool) ((NUMRIGHT:num->num) (n':num))
                    (a:A))
          ((NUMSUM:bool->num->num) (T:bool) (n:num))
      ==> (f1:num->A->bool) (n:num) = (f1':num->A->bool) (n:num) /\
          (f2:num->A->bool) (n:num) = (f2':num->A->bool) (n:num) [5]
        by ASM_SIMP_TAC [NUMSUM_DEST; ETA_AX];
      (!(b:bool).
           (\(n':num) (a:A).
                if (NUMLEFT:num->bool) (n':num)
                then (f1:num->A->bool) ((NUMRIGHT:num->num) (n':num))
                     (a:A)
                else (f2:num->A->bool) ((NUMRIGHT:num->num) (n':num))
                     (a:A))
           ((NUMSUM:bool->num->num) (b:bool) (n:num)) =
           (\(n':num) (a:A).
                if (NUMLEFT:num->bool) (n':num)
                then (f1':num->A->bool) ((NUMRIGHT:num->num) (n':num))
                     (a:A)
                else (f2':num->A->bool) ((NUMRIGHT:num->num) (n':num))
                     (a:A))
           ((NUMSUM:bool->num->num) (b:bool) (n:num)))
      ==> (f1:num->A->bool) (n:num) = (f1':num->A->bool) (n:num) /\
          (f2:num->A->bool) (n:num) = (f2':num->A->bool) (n:num) [6] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "T") th))
       (MP_TAC (SPEC (parse_term "F") th)))),5;
      (\(n':num) (a:A).
           if (NUMLEFT:num->bool) (n':num)
           then (f1:num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A)
           else (f2:num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A)) =
      (\(n':num) (a:A).
           if (NUMLEFT:num->bool) (n':num)
           then (f1':num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A)
           else (f2':num->A->bool) ((NUMRIGHT:num->num) (n':num)) (a:A))
      ==> (f1:num->A->bool) (n:num) = (f1':num->A->bool) (n:num) /\
          (f2:num->A->bool) (n:num) = (f2':num->A->bool) (n:num) [7] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "b:bool")))
     (C AP_THM (parse_term "NUMSUM b n")))),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [INJP]))),3,7;
    !(x:num).
        (f1:num->A->bool) (x:num) = (f1':num->A->bool) (x:num) /\
        (f2:num->A->bool) (x:num) = (f2':num->A->bool) (x:num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "n:num")),3,4;
    (!(x:num). (f1:num->A->bool) (x:num) = (f1':num->A->bool) (x:num)) /\
    (!(x:num). (f2:num->A->bool) (x:num) = (f2':num->A->bool) (x:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [AND_FORALL_THM]),3,8;
    (f1:num->A->bool) = (f1':num->A->bool) /\
    (f2:num->A->bool) = (f2':num->A->bool) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,10;
  (f1:num->A->bool) = (f1':num->A->bool) /\
  (f2:num->A->bool) = (f2':num->A->bool)
  ==> (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
      (f1:num->A->bool)
      (f2:num->A->bool) =
      (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
      (f1':num->A->bool)
      (f2':num->A->bool) [11]
  proof
    assume (f1:num->A->bool) = (f1':num->A->bool) /\
           (f2:num->A->bool) = (f2':num->A->bool) [12];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now, set up "constructor" and "bottom" element.                           *)
(* ------------------------------------------------------------------------- *)

let ZCONSTR = new_definition
  `ZCONSTR c i r :num->A->bool
     = INJP (INJN (SUC c)) (INJP (INJA i) (INJF r))`;;

let ZBOT = new_definition
  `ZBOT = INJP (INJN 0) (@z:num->A->bool. T)`;;

let ZCONSTR_ZBOT = Miz3_inline.prove
 (`!c i r. ~(ZCONSTR c i r :num->A->bool = ZBOT)`,
  ("@binding:ind_types.ml:144:4:ZCONSTR_ZBOT:0", {miz|!(c:num) (i:A) (r:num->num->A->bool).
    ~((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num) (i:A)
      (r:num->num->A->bool) =
      (ZBOT:num->A->bool)) [1] by REWRITE_TAC [ZCONSTR; ZBOT; INJP_INJ; INJN_INJ; NOT_SUC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Carve out an inductively defined set.                                     *)
(* ------------------------------------------------------------------------- *)

let ZRECSPACE_RULES,ZRECSPACE_INDUCT,ZRECSPACE_CASES =
  new_inductive_definition
   `ZRECSPACE (ZBOT:num->A->bool) /\
    (!c i r. (!n. ZRECSPACE (r n)) ==> ZRECSPACE (ZCONSTR c i r))`;;

let recspace_tydef =
  new_basic_type_definition "recspace" ("_mk_rec","_dest_rec")
  (CONJUNCT1 ZRECSPACE_RULES);;

(* ------------------------------------------------------------------------- *)
(* Define lifted constructors.                                               *)
(* ------------------------------------------------------------------------- *)

let BOTTOM = new_definition
  `BOTTOM = _mk_rec (ZBOT:num->A->bool)`;;

let CONSTR = new_definition
  `CONSTR c i r :(A)recspace
     = _mk_rec (ZCONSTR c i (\n. _dest_rec(r n)))`;;

(* ------------------------------------------------------------------------- *)
(* Some lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let MK_REC_INJ = Miz3_inline.prove
 (`!x y. (_mk_rec x :(A)recspace = _mk_rec y)
         ==> (ZRECSPACE x /\ ZRECSPACE y ==> (x = y))`,
  ("@binding:ind_types.ml:176:4:MK_REC_INJ:0", {miz|!(x:num->A->bool) (y:num->A->bool).
    (_mk_rec:(num->A->bool)->(A)recspace) (x:num->A->bool) =
    (_mk_rec:(num->A->bool)->(A)recspace) (y:num->A->bool)
    ==> (ZRECSPACE:(num->A->bool)->bool) (x:num->A->bool) /\
        (ZRECSPACE:(num->A->bool)->bool) (y:num->A->bool)
    ==> (x:num->A->bool) = (y:num->A->bool) [1]
proof
  let x y be num->A->bool;
  assume (_mk_rec:(num->A->bool)->(A)recspace) (x:num->A->bool) =
         (_mk_rec:(num->A->bool)->(A)recspace) (y:num->A->bool) [2];
  (_dest_rec:(A)recspace->num->A->bool)
  ((_mk_rec:(num->A->bool)->(A)recspace) (x:num->A->bool)) =
  (_dest_rec:(A)recspace->num->A->bool)
  ((_mk_rec:(num->A->bool)->(A)recspace) (y:num->A->bool)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),2;
  (_dest_rec:(A)recspace->num->A->bool)
  ((_mk_rec:(num->A->bool)->(A)recspace) (x:num->A->bool)) =
  (x:num->A->bool) /\
  (_dest_rec:(A)recspace->num->A->bool)
  ((_mk_rec:(num->A->bool)->(A)recspace) (y:num->A->bool)) =
  (y:num->A->bool)
  ==> (x:num->A->bool) = (y:num->A->bool) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [GSYM th])),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [snd recspace_tydef]),2,4;
|miz}));;

let DEST_REC_INJ = Miz3_inline.prove
 (`!x y. (_dest_rec x = _dest_rec y) <=> (x:(A)recspace = y)`,
  ("@binding:ind_types.ml:184:4:DEST_REC_INJ:0", {miz|!(x:(A)recspace) (y:(A)recspace).
    ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace) =
     (_dest_rec:(A)recspace->num->A->bool) (y:(A)recspace)) =
    (x:(A)recspace) =
    (y:(A)recspace) [1]
proof
  let x y be (A)recspace;
  (_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace) =
  (_dest_rec:(A)recspace->num->A->bool) (y:(A)recspace)
  ==> (x:(A)recspace) = (y:(A)recspace) [2]
  proof
    assume (_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace) =
           (_dest_rec:(A)recspace->num->A->bool) (y:(A)recspace) [3];
    (_mk_rec:(num->A->bool)->(A)recspace)
    ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace)) =
    (_mk_rec:(num->A->bool)->(A)recspace)
    ((_dest_rec:(A)recspace->num->A->bool) (y:(A)recspace))
    ==> (x:(A)recspace) = (y:(A)recspace) [4]
      by REWRITE_TAC [fst recspace_tydef];
    (x:(A)recspace) = (y:(A)recspace) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) MP_TAC (AP_TERM (parse_term "_mk_rec:(num->A->bool)->(A)recspace")))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  (x:(A)recspace) = (y:(A)recspace)
  ==> (_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace) =
      (_dest_rec:(A)recspace->num->A->bool) (y:(A)recspace) [6]
  proof
    assume (x:(A)recspace) = (y:(A)recspace) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that the set is freely inductively generated.                        *)
(* ------------------------------------------------------------------------- *)

let CONSTR_BOT = Miz3_inline.prove
 (`!c i r. ~(CONSTR c i r :(A)recspace = BOTTOM)`,
  ("@binding:ind_types.ml:195:4:CONSTR_BOT:0", {miz|!(c:num) (i:A) (r:num->(A)recspace).
    ~((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num) (i:A)
      (r:num->(A)recspace) =
      (BOTTOM:(A)recspace)) [1]
proof
  let c be num;
  let i be A;
  let r be num->(A)recspace;
  !(n:num).
      (ZRECSPACE:(num->A->bool)->bool)
      ((\(n':num).
            (_dest_rec:(A)recspace->num->A->bool)
            ((r:num->(A)recspace) (n':num)))
      (n:num)) [2]
    by REWRITE_TAC [fst recspace_tydef; snd recspace_tydef];
  (ZRECSPACE:(num->A->bool)->bool)
  ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num) (i:A)
  (\(n:num).
       (_dest_rec:(A)recspace->num->A->bool)
       ((r:num->(A)recspace) (n:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES)),2;
  ((ZRECSPACE:(num->A->bool)->bool)
   ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num) (i:A)
   (\(n:num).
        (_dest_rec:(A)recspace->num->A->bool)
        ((r:num->(A)recspace) (n:num)))) /\
   (ZRECSPACE:(num->A->bool)->bool) (ZBOT:num->A->bool)
   ==> (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num)
       (i:A)
       (\(n:num).
            (_dest_rec:(A)recspace->num->A->bool)
            ((r:num->(A)recspace) (n:num))) =
       (ZBOT:num->A->bool))
  ==> (F:bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ZCONSTR_ZBOT; ZRECSPACE_RULES]),3;
  ~((_mk_rec:(num->A->bool)->(A)recspace)
    ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num) (i:A)
    (\(n:num).
         (_dest_rec:(A)recspace->num->A->bool)
         ((r:num->(A)recspace) (n:num)))) =
    (_mk_rec:(num->A->bool)->(A)recspace) (ZBOT:num->A->bool)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP MK_REC_INJ))),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONSTR; BOTTOM]),5;
|miz}));;

let CONSTR_INJ = Miz3_inline.prove
 (`!c1 i1 r1 c2 i2 r2. (CONSTR c1 i1 r1 :(A)recspace = CONSTR c2 i2 r2) <=>
                       (c1 = c2) /\ (i1 = i2) /\ (r1 = r2)`,
  ("@binding:ind_types.ml:203:4:CONSTR_INJ:0", {miz|!(c1:num) (i1:A) (r1:num->(A)recspace) (c2:num) (i2:A) 
    (r2:num->(A)recspace).
    ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c1:num) (i1:A)
     (r1:num->(A)recspace) =
     (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c2:num) (i2:A)
     (r2:num->(A)recspace)) =
    ((c1:num) = (c2:num) /\
     (i1:A) = (i2:A) /\
     (r1:num->(A)recspace) = (r2:num->(A)recspace)) [1]
proof
  !(c1:num) (c2:num) (i1:A) (i2:A) (r1:num->(A)recspace) 
      (r2:num->(A)recspace).
      ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c1:num) (i1:A)
       (r1:num->(A)recspace) =
       (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c2:num) (i2:A)
       (r2:num->(A)recspace)) =
      ((c1:num) = (c2:num) /\
       (i1:A) = (i2:A) /\
       (r1:num->(A)recspace) = (r2:num->(A)recspace)) [2]
  proof
    let c1 c2 be num;
    let i1 i2 be A;
    let r1 r2 be num->(A)recspace;
    (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c1:num) (i1:A)
    (r1:num->(A)recspace) =
    (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c2:num) (i2:A)
    (r2:num->(A)recspace)
    ==> (c1:num) = (c2:num) /\
        (i1:A) = (i2:A) /\
        (r1:num->(A)recspace) = (r2:num->(A)recspace) [3]
    proof
      assume (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c1:num)
             (i1:A)
             (r1:num->(A)recspace) =
             (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c2:num)
             (i2:A)
             (r2:num->(A)recspace) [4];
      !(n:num).
          (ZRECSPACE:(num->A->bool)->bool)
          ((\(n':num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r1:num->(A)recspace) (n':num)))
          (n:num)) [5]
        by REWRITE_TAC [fst recspace_tydef; snd recspace_tydef];
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
       (i1:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r1:num->(A)recspace) (n:num)))) [6]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES)),5;
      !(n:num).
          (ZRECSPACE:(num->A->bool)->bool)
          ((\(n':num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r2:num->(A)recspace) (n':num)))
          (n:num)) [7]
        by REWRITE_TAC [fst recspace_tydef; snd recspace_tydef];
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
       (i2:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r2:num->(A)recspace) (n:num)))) [8]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES)),7;
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
       (i1:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r1:num->(A)recspace) (n:num)))) /\
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
       (i2:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r2:num->(A)recspace) (n:num)))) [9]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),6,8;
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
       (i1:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r1:num->(A)recspace) (n:num)))) /\
      (ZRECSPACE:(num->A->bool)->bool)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
       (i2:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r2:num->(A)recspace) (n:num))))
      ==> ((ZRECSPACE:(num->A->bool)->bool)
           ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
            (c1:num)
            (i1:A)
           (\(n:num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r1:num->(A)recspace) (n:num)))) /\
           (ZRECSPACE:(num->A->bool)->bool)
           ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
            (c2:num)
            (i2:A)
           (\(n:num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r2:num->(A)recspace) (n:num))))
           ==> (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c1:num)
               (i1:A)
               (\(n:num).
                    (_dest_rec:(A)recspace->num->A->bool)
                    ((r1:num->(A)recspace) (n:num))) =
               (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c2:num)
               (i2:A)
               (\(n:num).
                    (_dest_rec:(A)recspace->num->A->bool)
                    ((r2:num->(A)recspace) (n:num))))
      ==> (c1:num) = (c2:num) /\
          (i1:A) = (i2:A) /\
          (r1:num->(A)recspace) = (r2:num->(A)recspace) [10]
      proof
        assume (ZRECSPACE:(num->A->bool)->bool)
               ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                (c1:num)
                (i1:A)
               (\(n:num).
                    (_dest_rec:(A)recspace->num->A->bool)
                    ((r1:num->(A)recspace) (n:num)))) /\
               (ZRECSPACE:(num->A->bool)->bool)
               ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                (c2:num)
                (i2:A)
               (\(n:num).
                    (_dest_rec:(A)recspace->num->A->bool)
                    ((r2:num->(A)recspace) (n:num)))) [11];
        (SUC:num->num) (c1:num) = (SUC:num->num) (c2:num) /\
        (i1:A) = (i2:A) /\
        (!(x:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r1:num->(A)recspace) (x:num)) =
             (_dest_rec:(A)recspace->num->A->bool)
             ((r2:num->(A)recspace) (x:num)))
        ==> (c1:num) = (c2:num) /\
            (i1:A) = (i2:A) /\
            (!(x:num).
                 (r1:num->(A)recspace) (x:num) =
                 (r2:num->(A)recspace) (x:num)) [12]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SUC_INJ; DEST_REC_INJ]),11;
        (SUC:num->num) (c1:num) = (SUC:num->num) (c2:num) /\
        (i1:A) = (i2:A) /\
        (!(x:num).
             (\(n:num).
                  (_dest_rec:(A)recspace->num->A->bool)
                  ((r1:num->(A)recspace) (n:num)))
             (x:num) =
             (\(n:num).
                  (_dest_rec:(A)recspace->num->A->bool)
                  ((r2:num->(A)recspace) (n:num)))
             (x:num))
        ==> (c1:num) = (c2:num) /\
            (i1:A) = (i2:A) /\
            (!(x:num).
                 (r1:num->(A)recspace) (x:num) =
                 (r2:num->(A)recspace) (x:num)) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC),11,12;
        (SUC:num->num) (c1:num) = (SUC:num->num) (c2:num) /\
        (i1:A) = (i2:A) /\
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r1:num->(A)recspace) (n:num))) =
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r2:num->(A)recspace) (n:num)))
        ==> (c1:num) = (c2:num) /\
            (i1:A) = (i2:A) /\
            (r1:num->(A)recspace) = (r2:num->(A)recspace) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),11,13;
        (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
        ((INJN:num->num->A->bool) ((SUC:num->num) (c1:num)))
        ((INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
         ((INJA:A->num->A->bool) (i1:A))
        ((INJF:(num->num->A->bool)->num->A->bool)
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r1:num->(A)recspace) (n:num))))) =
        (INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
        ((INJN:num->num->A->bool) ((SUC:num->num) (c2:num)))
        ((INJP:(num->A->bool)->(num->A->bool)->num->A->bool)
         ((INJA:A->num->A->bool) (i2:A))
        ((INJF:(num->num->A->bool)->num->A->bool)
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r2:num->(A)recspace) (n:num)))))
        ==> (c1:num) = (c2:num) /\
            (i1:A) = (i2:A) /\
            (r1:num->(A)recspace) = (r2:num->(A)recspace) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INJP_INJ; INJN_INJ; INJF_INJ; INJA_INJ]),11,14;
        (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
        (i1:A)
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r1:num->(A)recspace) (n:num))) =
        (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
        (i2:A)
        (\(n:num).
             (_dest_rec:(A)recspace->num->A->bool)
             ((r2:num->(A)recspace) (n:num)))
        ==> (c1:num) = (c2:num) /\
            (i1:A) = (i2:A) /\
            (r1:num->(A)recspace) = (r2:num->(A)recspace) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ZCONSTR]),11,15;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),11,16;
      ((ZRECSPACE:(num->A->bool)->bool)
       ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
        (i1:A)
       (\(n:num).
            (_dest_rec:(A)recspace->num->A->bool)
            ((r1:num->(A)recspace) (n:num)))) /\
       (ZRECSPACE:(num->A->bool)->bool)
       ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
        (i2:A)
       (\(n:num).
            (_dest_rec:(A)recspace->num->A->bool)
            ((r2:num->(A)recspace) (n:num))))
       ==> (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
           (i1:A)
           (\(n:num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r1:num->(A)recspace) (n:num))) =
           (ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
           (i2:A)
           (\(n:num).
                (_dest_rec:(A)recspace->num->A->bool)
                ((r2:num->(A)recspace) (n:num))))
      ==> (c1:num) = (c2:num) /\
          (i1:A) = (i2:A) /\
          (r1:num->(A)recspace) = (r2:num->(A)recspace) [17]
        by MIZ3_HOL_BRANCHES [] 2 (W ((o) ((o) (C SUBGOAL_THEN ASSUME_TAC) (funpow 2 lhand)) snd)),9,10;
      (_mk_rec:(num->A->bool)->(A)recspace)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c1:num)
       (i1:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r1:num->(A)recspace) (n:num)))) =
      (_mk_rec:(num->A->bool)->(A)recspace)
      ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c2:num)
       (i2:A)
      (\(n:num).
           (_dest_rec:(A)recspace->num->A->bool)
           ((r2:num->(A)recspace) (n:num))))
      ==> (c1:num) = (c2:num) /\
          (i1:A) = (i2:A) /\
          (r1:num->(A)recspace) = (r2:num->(A)recspace) [18]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP MK_REC_INJ))),17;
      (c1:num) = (c2:num) /\
      (i1:A) = (i2:A) /\
      (r1:num->(A)recspace) = (r2:num->(A)recspace) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (REWRITE_RULE [CONSTR]))),4,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,19;
    (c1:num) = (c2:num) /\
    (i1:A) = (i2:A) /\
    (r1:num->(A)recspace) = (r2:num->(A)recspace)
    ==> (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c1:num)
        (i1:A)
        (r1:num->(A)recspace) =
        (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c2:num)
        (i2:A)
        (r2:num->(A)recspace) [20]
    proof
      assume (c1:num) = (c2:num) /\
             (i1:A) = (i2:A) /\
             (r1:num->(A)recspace) = (r2:num->(A)recspace) [21];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),21;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONSTR_IND = Miz3_inline.prove
 (`!P. P(BOTTOM) /\
       (!c i r. (!n. P(r n)) ==> P(CONSTR c i r))
       ==> !x:(A)recspace. P(x)`,
  ("@binding:ind_types.ml:217:4:CONSTR_IND:0", {miz|!(P:(A)recspace->bool).
    (P:(A)recspace->bool) (BOTTOM:(A)recspace) /\
    (!(c:num) (i:A) (r:num->(A)recspace).
         (!(n:num).
              (P:(A)recspace->bool) ((r:num->(A)recspace) (n:num)))
         ==> (P:(A)recspace->bool)
             ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num)
              (i:A)
             (r:num->(A)recspace)))
    ==> (!(x:(A)recspace). (P:(A)recspace->bool) (x:(A)recspace)) [1]
proof
  !(P:(A)recspace->bool) (x:(A)recspace).
      (!(c:num) (i:A) (r:num->(A)recspace).
           (!(n:num).
                (P:(A)recspace->bool) ((r:num->(A)recspace) (n:num)))
           ==> (P:(A)recspace->bool)
               ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                (c:num)
                (i:A)
               (r:num->(A)recspace)))
      ==> (P:(A)recspace->bool) (BOTTOM:(A)recspace)
      ==> (P:(A)recspace->bool) (x:(A)recspace) [2]
  proof
    let P be (A)recspace->bool;
    let x be (A)recspace;
    assume !(c:num) (i:A) (r:num->(A)recspace).
               (!(n:num).
                    (P:(A)recspace->bool)
                    ((r:num->(A)recspace) (n:num)))
               ==> (P:(A)recspace->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace)) [3];
    assume (P:(A)recspace->bool) (BOTTOM:(A)recspace) [4];
    !(c:num) (i:A) (r:num->num->A->bool).
        (!(n:num).
             (ZRECSPACE:(num->A->bool)->bool)
             ((r:num->num->A->bool) (n:num)) /\
             (P:(A)recspace->bool)
             ((_mk_rec:(num->A->bool)->(A)recspace)
             ((r:num->num->A->bool) (n:num))))
        ==> (ZRECSPACE:(num->A->bool)->bool)
            ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
             (c:num)
             (i:A)
            (r:num->num->A->bool)) /\
            (P:(A)recspace->bool)
            ((_mk_rec:(num->A->bool)->(A)recspace)
            ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
             (c:num)
             (i:A)
            (r:num->num->A->bool))) [5]
    proof
      let c be num;
      let i be A;
      let r be num->num->A->bool;
      (!(n:num).
           (P:(A)recspace->bool)
           ((_mk_rec:(num->A->bool)->(A)recspace)
           ((r:num->num->A->bool) (n:num))))
      ==> (!(n:num).
               (ZRECSPACE:(num->A->bool)->bool)
               ((r:num->num->A->bool) (n:num)))
      ==> (ZRECSPACE:(num->A->bool)->bool)
          ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num)
           (i:A)
          (r:num->num->A->bool)) [6]
      proof
        assume !(n:num).
                   (P:(A)recspace->bool)
                   ((_mk_rec:(num->A->bool)->(A)recspace)
                   ((r:num->num->A->bool) (n:num))) [7];
        assume !(n:num).
                   (ZRECSPACE:(num->A->bool)->bool)
                   ((r:num->num->A->bool) (n:num)) [8];
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 ZRECSPACE_RULES)),4,3,8,7,8;
      (!(n:num).
           (P:(A)recspace->bool)
           ((_mk_rec:(num->A->bool)->(A)recspace)
           ((r:num->num->A->bool) (n:num))))
      ==> (!(n:num).
               (ZRECSPACE:(num->A->bool)->bool)
               ((r:num->num->A->bool) (n:num)))
      ==> (P:(A)recspace->bool)
          ((_mk_rec:(num->A->bool)->(A)recspace)
          ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num)
           (i:A)
          (r:num->num->A->bool))) [9]
      proof
        assume !(n:num).
                   (P:(A)recspace->bool)
                   ((_mk_rec:(num->A->bool)->(A)recspace)
                   ((r:num->num->A->bool) (n:num))) [10];
        assume !(n:num).
                   (ZRECSPACE:(num->A->bool)->bool)
                   ((r:num->num->A->bool) (n:num)) [11];
        (!(n:num).
             (P:(A)recspace->bool)
             ((_mk_rec:(num->A->bool)->(A)recspace)
             ((r:num->num->A->bool) (n:num))))
        ==> (!(n:num).
                 (_dest_rec:(A)recspace->num->A->bool)
                 ((_mk_rec:(num->A->bool)->(A)recspace)
                 ((r:num->num->A->bool) (n:num))) =
                 (r:num->num->A->bool) (n:num))
        ==> (!(c':num) (i':A).
                 (P:(A)recspace->bool)
                 ((_mk_rec:(num->A->bool)->(A)recspace)
                 ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                  (c':num)
                  (i':A)
                 (\(n:num).
                      (_dest_rec:(A)recspace->num->A->bool)
                      ((_mk_rec:(num->A->bool)->(A)recspace)
                      ((r:num->num->A->bool) (n:num)))))))
        ==> (P:(A)recspace->bool)
            ((_mk_rec:(num->A->bool)->(A)recspace)
            ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
             (c:num)
             (i:A)
            (r:num->num->A->bool))) [12]
        proof
          assume !(n:num).
                     (P:(A)recspace->bool)
                     ((_mk_rec:(num->A->bool)->(A)recspace)
                     ((r:num->num->A->bool) (n:num))) [13];
          assume !(n:num).
                     (_dest_rec:(A)recspace->num->A->bool)
                     ((_mk_rec:(num->A->bool)->(A)recspace)
                     ((r:num->num->A->bool) (n:num))) =
                     (r:num->num->A->bool) (n:num) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [ETA_AX]),4,3,14,13;
        (!(c':num) (i':A).
             (P:(A)recspace->bool)
             ((_mk_rec:(num->A->bool)->(A)recspace)
             ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
              (c':num)
              (i':A)
             (\(n:num).
                  (_dest_rec:(A)recspace->num->A->bool)
                  ((_mk_rec:(num->A->bool)->(A)recspace)
                  ((r:num->num->A->bool) (n:num)))))))
        ==> (P:(A)recspace->bool)
            ((_mk_rec:(num->A->bool)->(A)recspace)
            ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
             (c:num)
             (i:A)
            (r:num->num->A->bool))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [snd recspace_tydef])),4,3,11,10,12;
        (!(c':num) (i':A).
             (P:(A)recspace->bool)
             ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c':num)
              (i':A)
             (\(n:num).
                  (_mk_rec:(num->A->bool)->(A)recspace)
                  ((r:num->num->A->bool) (n:num)))))
        ==> (P:(A)recspace->bool)
            ((_mk_rec:(num->A->bool)->(A)recspace)
            ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
             (c:num)
             (i:A)
            (r:num->num->A->bool))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONSTR]),4,3,11,10,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN MP_TAC)),4,3,11,10,16;
      (!(n:num).
           (ZRECSPACE:(num->A->bool)->bool)
           ((r:num->num->A->bool) (n:num))) /\
      (!(n:num).
           (P:(A)recspace->bool)
           ((_mk_rec:(num->A->bool)->(A)recspace)
           ((r:num->num->A->bool) (n:num))))
      ==> (ZRECSPACE:(num->A->bool)->bool)
          ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num)
           (i:A)
          (r:num->num->A->bool)) /\
          (P:(A)recspace->bool)
          ((_mk_rec:(num->A->bool)->(A)recspace)
          ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool) (c:num)
           (i:A)
          (r:num->num->A->bool))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,3,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,3,17;
    (!(c:num) (i:A) (r:num->num->A->bool).
         (!(n:num).
              (ZRECSPACE:(num->A->bool)->bool)
              ((r:num->num->A->bool) (n:num)) /\
              (P:(A)recspace->bool)
              ((_mk_rec:(num->A->bool)->(A)recspace)
              ((r:num->num->A->bool) (n:num))))
         ==> (ZRECSPACE:(num->A->bool)->bool)
             ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
              (c:num)
              (i:A)
             (r:num->num->A->bool)) /\
             (P:(A)recspace->bool)
             ((_mk_rec:(num->A->bool)->(A)recspace)
             ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
              (c:num)
              (i:A)
             (r:num->num->A->bool))))
    ==> ((!(c:num) (i:A) (r:num->num->A->bool).
              (!(n:num).
                   (ZRECSPACE:(num->A->bool)->bool)
                   ((r:num->num->A->bool) (n:num)) /\
                   (P:(A)recspace->bool)
                   ((_mk_rec:(num->A->bool)->(A)recspace)
                   ((r:num->num->A->bool) (n:num))))
              ==> (ZRECSPACE:(num->A->bool)->bool)
                  ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                   (c:num)
                   (i:A)
                  (r:num->num->A->bool)) /\
                  (P:(A)recspace->bool)
                  ((_mk_rec:(num->A->bool)->(A)recspace)
                  ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                   (c:num)
                   (i:A)
                  (r:num->num->A->bool))))
         ==> (!(a:num->A->bool).
                  (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool)
                  ==> (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool) /\
                      (P:(A)recspace->bool)
                      ((_mk_rec:(num->A->bool)->(A)recspace)
                      (a:num->A->bool))))
    ==> (P:(A)recspace->bool) (x:(A)recspace) [18]
    proof
      assume !(c:num) (i:A) (r:num->num->A->bool).
                 (!(n:num).
                      (ZRECSPACE:(num->A->bool)->bool)
                      ((r:num->num->A->bool) (n:num)) /\
                      (P:(A)recspace->bool)
                      ((_mk_rec:(num->A->bool)->(A)recspace)
                      ((r:num->num->A->bool) (n:num))))
                 ==> (ZRECSPACE:(num->A->bool)->bool)
                     ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                      (c:num)
                      (i:A)
                     (r:num->num->A->bool)) /\
                     (P:(A)recspace->bool)
                     ((_mk_rec:(num->A->bool)->(A)recspace)
                     ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
                      (c:num)
                      (i:A)
                     (r:num->num->A->bool))) [19];
      (ZRECSPACE:(num->A->bool)->bool)
      ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace)) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [fst recspace_tydef; snd recspace_tydef]),4,3,19;
      ((ZRECSPACE:(num->A->bool)->bool)
       ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace))
       ==> (P:(A)recspace->bool) (x:(A)recspace))
      ==> (P:(A)recspace->bool) (x:(A)recspace) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,19,20;
      ((ZRECSPACE:(num->A->bool)->bool)
       ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace))
       ==> (ZRECSPACE:(num->A->bool)->bool)
           ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace)) /\
           (P:(A)recspace->bool) (x:(A)recspace))
      ==> (P:(A)recspace->bool) (x:(A)recspace) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ITAUT (parse_term "(a ==> a /\\ b) <=> (a ==> b)")]),4,3,19,21;
      ((ZRECSPACE:(num->A->bool)->bool)
       ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace))
       ==> (ZRECSPACE:(num->A->bool)->bool)
           ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace)) /\
           (P:(A)recspace->bool)
           ((_mk_rec:(num->A->bool)->(A)recspace)
           ((_dest_rec:(A)recspace->num->A->bool) (x:(A)recspace))))
      ==> (P:(A)recspace->bool) (x:(A)recspace) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [fst recspace_tydef]),4,3,19,22;
      (!(a:num->A->bool).
           (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool)
           ==> (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool) /\
               (P:(A)recspace->bool)
               ((_mk_rec:(num->A->bool)->(A)recspace) (a:num->A->bool)))
      ==> (P:(A)recspace->bool) (x:(A)recspace) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "_dest_rec (x:(A)recspace)")))),4,3,19,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,19,24;
    ((!(c:num) (i:A) (r:num->num->A->bool).
          (!(n:num).
               (ZRECSPACE:(num->A->bool)->bool)
               ((r:num->num->A->bool) (n:num)) /\
               (P:(A)recspace->bool)
               ((_mk_rec:(num->A->bool)->(A)recspace)
               ((r:num->num->A->bool) (n:num))))
          ==> (ZRECSPACE:(num->A->bool)->bool)
              ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c:num)
               (i:A)
              (r:num->num->A->bool)) /\
              (P:(A)recspace->bool)
              ((_mk_rec:(num->A->bool)->(A)recspace)
              ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c:num)
               (i:A)
              (r:num->num->A->bool))))
     ==> (!(a:num->A->bool).
              (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool)
              ==> (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool) /\
                  (P:(A)recspace->bool)
                  ((_mk_rec:(num->A->bool)->(A)recspace)
                  (a:num->A->bool))))
    ==> (P:(A)recspace->bool) (x:(A)recspace) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (W ((o) ((o) (C SUBGOAL_THEN ASSUME_TAC) (funpow 2 lhand)) snd)),4,3,5,18;
    (((ZRECSPACE:(num->A->bool)->bool) (ZBOT:num->A->bool) /\
      (P:(A)recspace->bool)
      ((_mk_rec:(num->A->bool)->(A)recspace) (ZBOT:num->A->bool))) /\
     (!(c:num) (i:A) (r:num->num->A->bool).
          (!(n:num).
               (ZRECSPACE:(num->A->bool)->bool)
               ((r:num->num->A->bool) (n:num)) /\
               (P:(A)recspace->bool)
               ((_mk_rec:(num->A->bool)->(A)recspace)
               ((r:num->num->A->bool) (n:num))))
          ==> (ZRECSPACE:(num->A->bool)->bool)
              ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c:num)
               (i:A)
              (r:num->num->A->bool)) /\
              (P:(A)recspace->bool)
              ((_mk_rec:(num->A->bool)->(A)recspace)
              ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c:num)
               (i:A)
              (r:num->num->A->bool))))
     ==> (!(a:num->A->bool).
              (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool)
              ==> (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool) /\
                  (P:(A)recspace->bool)
                  ((_mk_rec:(num->A->bool)->(A)recspace)
                  (a:num->A->bool))))
    ==> (P:(A)recspace->bool) (x:(A)recspace) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ZRECSPACE_RULES; GSYM BOTTOM]),4,3,25;
    ((\(z:num->A->bool).
          (ZRECSPACE:(num->A->bool)->bool) (z:num->A->bool) /\
          (P:(A)recspace->bool)
          ((_mk_rec:(num->A->bool)->(A)recspace) (z:num->A->bool)))
     (ZBOT:num->A->bool) /\
     (!(c:num) (i:A) (r:num->num->A->bool).
          (!(n:num).
               (\(z:num->A->bool).
                    (ZRECSPACE:(num->A->bool)->bool) (z:num->A->bool) /\
                    (P:(A)recspace->bool)
                    ((_mk_rec:(num->A->bool)->(A)recspace)
                    (z:num->A->bool)))
               ((r:num->num->A->bool) (n:num)))
          ==> (\(z:num->A->bool).
                   (ZRECSPACE:(num->A->bool)->bool) (z:num->A->bool) /\
                   (P:(A)recspace->bool)
                   ((_mk_rec:(num->A->bool)->(A)recspace)
                   (z:num->A->bool)))
              ((ZCONSTR:num->A->(num->num->A->bool)->num->A->bool)
               (c:num)
               (i:A)
              (r:num->num->A->bool)))
     ==> (!(a:num->A->bool).
              (ZRECSPACE:(num->A->bool)->bool) (a:num->A->bool)
              ==> (\(z:num->A->bool).
                       (ZRECSPACE:(num->A->bool)->bool)
                       (z:num->A->bool) /\
                       (P:(A)recspace->bool)
                       ((_mk_rec:(num->A->bool)->(A)recspace)
                       (z:num->A->bool)))
                  (a:num->A->bool)))
    ==> (P:(A)recspace->bool) (x:(A)recspace) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC),4,3,26;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC (parse_term "\\z:num->A->bool. ZRECSPACE(z) /\\ P(_mk_rec z)")
     ZRECSPACE_INDUCT)),4,3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now prove the recursion theorem (this subcase is all we need).            *)
(* ------------------------------------------------------------------------- *)

let CONSTR_REC = Miz3_inline.prove
 (`!Fn:num->A->(num->(A)recspace)->(num->B)->B.
     ?f. (!c i r. f (CONSTR c i r) = Fn c i r (\n. f (r n)))`,
  ("@binding:ind_types.ml:244:4:CONSTR_REC:0", {miz|!(Fn:num->A->(num->(A)recspace)->(num->B)->B).
    ?(f:(A)recspace->B).
        !(c:num) (i:A) (r:num->(A)recspace).
            (f:(A)recspace->B)
            ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num)
             (i:A)
            (r:num->(A)recspace)) =
            (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num) (i:A)
            (r:num->(A)recspace)
            (\(n:num).
                 (f:(A)recspace->B) ((r:num->(A)recspace) (n:num))) [1]
proof
  let Fn be num->A->(num->(A)recspace)->(num->B)->B;
  !(b:B).
      (?(Z:(A)recspace->B->bool).
           ((Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) /\
            (!(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                 (!(n:num).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y:num->B) (n:num)))
                 ==> (Z:(A)recspace->B->bool)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace))
                     ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace)
                     (y:num->B)))) /\
           (!(Z':(A)recspace->B->bool).
                (Z':(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) /\
                (!(c:num) (i:A) (r:num->(A)recspace) 
                     (y:num->B).
                     (!(n:num).
                          (Z':(A)recspace->B->bool)
                          ((r:num->(A)recspace) (n:num))
                          ((y:num->B) (n:num)))
                     ==> (Z':(A)recspace->B->bool)
                         ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                          (c:num)
                          (i:A)
                         (r:num->(A)recspace))
                         ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                          (c:num)
                          (i:A)
                          (r:num->(A)recspace)
                         (y:num->B)))
                ==> (!(a0:(A)recspace) (a1:B).
                         (Z:(A)recspace->B->bool) (a0:(A)recspace)
                         (a1:B)
                         ==> (Z':(A)recspace->B->bool) (a0:(A)recspace)
                             (a1:B))) /\
           (!(a0:(A)recspace) (a1:B).
                (Z:(A)recspace->B->bool) (a0:(A)recspace) (a1:B) =
                ((a0:(A)recspace) = (BOTTOM:(A)recspace) /\
                 (a1:B) = (b:B) \/
                 (?(c:num) (i:A) (r:num->(A)recspace) 
                      (y:num->B).
                      (a0:(A)recspace) =
                      (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace) /\
                      (a1:B) =
                      (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace)
                      (y:num->B) /\
                      (!(n:num).
                           (Z:(A)recspace->B->bool)
                           ((r:num->(A)recspace) (n:num))
                           ((y:num->B) (n:num)))))))
      ==> (?(f:(A)recspace->B).
               !(c:num) (i:A) (r:num->(A)recspace).
                   (f:(A)recspace->B)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace)) =
                   (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                   (i:A)
                   (r:num->(A)recspace)
                   (\(n:num).
                        (f:(A)recspace->B)
                        ((r:num->(A)recspace) (n:num)))) [2]
  proof
    let b be B;
    !(Z:(A)recspace->B->bool).
        (!(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
             (!(n:num).
                  (Z:(A)recspace->B->bool)
                  ((r:num->(A)recspace) (n:num))
                  ((y:num->B) (n:num)))
             ==> (Z:(A)recspace->B->bool)
                 ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                  (c:num)
                  (i:A)
                 (r:num->(A)recspace))
                 ((Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                  (i:A)
                  (r:num->(A)recspace)
                 (y:num->B)))
        ==> (Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B)
        ==> (!(Z':(A)recspace->B->bool).
                 (Z':(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) /\
                 (!(c:num) (i:A) (r:num->(A)recspace) 
                      (y:num->B).
                      (!(n:num).
                           (Z':(A)recspace->B->bool)
                           ((r:num->(A)recspace) (n:num))
                           ((y:num->B) (n:num)))
                      ==> (Z':(A)recspace->B->bool)
                          ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                           (c:num)
                           (i:A)
                          (r:num->(A)recspace))
                          ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                           (c:num)
                           (i:A)
                           (r:num->(A)recspace)
                          (y:num->B)))
                 ==> (!(a0:(A)recspace) (a1:B).
                          (Z:(A)recspace->B->bool) (a0:(A)recspace)
                          (a1:B)
                          ==> (Z':(A)recspace->B->bool)
                              (a0:(A)recspace)
                              (a1:B))) /\
            (!(a0:(A)recspace) (a1:B).
                 (Z:(A)recspace->B->bool) (a0:(A)recspace) (a1:B) =
                 ((a0:(A)recspace) = (BOTTOM:(A)recspace) /\
                  (a1:B) = (b:B) \/
                  (?(c:num) (i:A) (r:num->(A)recspace) 
                       (y:num->B).
                       (a0:(A)recspace) =
                       (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace) /\
                       (a1:B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace)
                       (y:num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r:num->(A)recspace) (n:num))
                            ((y:num->B) (n:num))))))
        ==> (?(f:(A)recspace->B).
                 !(c:num) (i:A) (r:num->(A)recspace).
                     (f:(A)recspace->B)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace)) =
                     (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                     (c:num)
                     (i:A)
                     (r:num->(A)recspace)
                     (\(n:num).
                          (f:(A)recspace->B)
                          ((r:num->(A)recspace) (n:num)))) [3]
    proof
      let Z be (A)recspace->B->bool;
      assume !(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                 (!(n:num).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y:num->B) (n:num)))
                 ==> (Z:(A)recspace->B->bool)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace))
                     ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace)
                     (y:num->B)) [4];
      assume (Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) [5];
      (!(a0:(A)recspace) (a1:B).
           ((a0:(A)recspace) = (BOTTOM:(A)recspace) /\ (a1:B) = (b:B) \/
            (?(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                 (a0:(A)recspace) =
                 (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                 (c:num)
                 (i:A)
                 (r:num->(A)recspace) /\
                 (a1:B) =
                 (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                 (i:A)
                 (r:num->(A)recspace)
                 (y:num->B) /\
                 (!(n:num).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y:num->B) (n:num))))) =
           (Z:(A)recspace->B->bool) (a0:(A)recspace) (a1:B))
      ==> (!(Z':(A)recspace->B->bool).
               (Z':(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) /\
               (!(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                    (!(n:num).
                         (Z':(A)recspace->B->bool)
                         ((r:num->(A)recspace) (n:num))
                         ((y:num->B) (n:num)))
                    ==> (Z':(A)recspace->B->bool)
                        ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c:num)
                         (i:A)
                        (r:num->(A)recspace))
                        ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace)
                        (y:num->B)))
               ==> (!(a0:(A)recspace) (a1:B).
                        (Z:(A)recspace->B->bool) (a0:(A)recspace)
                        (a1:B)
                        ==> (Z':(A)recspace->B->bool) (a0:(A)recspace)
                            (a1:B)))
      ==> (?(f:(A)recspace->B).
               !(c:num) (i:A) (r:num->(A)recspace).
                   (f:(A)recspace->B)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace)) =
                   (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                   (i:A)
                   (r:num->(A)recspace)
                   (\(n:num).
                        (f:(A)recspace->B)
                        ((r:num->(A)recspace) (n:num)))) [6]
      proof
        assume !(a0:(A)recspace) (a1:B).
                   ((a0:(A)recspace) = (BOTTOM:(A)recspace) /\
                    (a1:B) = (b:B) \/
                    (?(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                         (a0:(A)recspace) =
                         (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace) /\
                         (a1:B) =
                         (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace)
                         (y:num->B) /\
                         (!(n:num).
                              (Z:(A)recspace->B->bool)
                              ((r:num->(A)recspace) (n:num))
                              ((y:num->B) (n:num))))) =
                   (Z:(A)recspace->B->bool) (a0:(A)recspace) (a1:B) [7];
        assume !(Z':(A)recspace->B->bool).
                   (Z':(A)recspace->B->bool) (BOTTOM:(A)recspace) (b:B) /\
                   (!(c:num) (i:A) (r:num->(A)recspace) (y:num->B).
                        (!(n:num).
                             (Z':(A)recspace->B->bool)
                             ((r:num->(A)recspace) (n:num))
                             ((y:num->B) (n:num)))
                        ==> (Z':(A)recspace->B->bool)
                            ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                             (c:num)
                             (i:A)
                            (r:num->(A)recspace))
                            ((Fn:num->A->(num->(A)recspace)->(num->B)->B)
                             (c:num)
                             (i:A)
                             (r:num->(A)recspace)
                            (y:num->B)))
                   ==> (!(a0:(A)recspace) (a1:B).
                            (Z:(A)recspace->B->bool) (a0:(A)recspace)
                            (a1:B)
                            ==> (Z':(A)recspace->B->bool)
                                (a0:(A)recspace)
                                (a1:B)) [8];
        ?!(y:B).
            (BOTTOM:(A)recspace) = (BOTTOM:(A)recspace) /\
            (y:B) = (b:B) \/
            (?(c:num) (i:A) (r:num->(A)recspace) (y':num->B).
                 (BOTTOM:(A)recspace) =
                 (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                 (c:num)
                 (i:A)
                 (r:num->(A)recspace) /\
                 (y:B) =
                 (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                 (i:A)
                 (r:num->(A)recspace)
                 (y':num->B) /\
                 (!(n:num).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y':num->B) (n:num)))) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [GSYM CONSTR_BOT; EXISTS_UNIQUE_REFL]),5,4,8,7;
        ?!(y:B). (Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (y:B) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (fun t -> GEN_REWRITE_TAC BINDER_CONV [GSYM t])),5,4,8,7,9;
        !(c:num) (i:A) (r:num->(A)recspace).
            (!(n:num).
                 ?!(y:B).
                     (Z:(A)recspace->B->bool)
                     ((r:num->(A)recspace) (n:num))
                     (y:B))
            ==> (?!(y:B).
                     (Z:(A)recspace->B->bool)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace))
                     (y:B)) [11]
        proof
          let c be num;
          let i be A;
          let r be num->(A)recspace;
          (!(n:num) (y:B) (x':B).
               (Z:(A)recspace->B->bool) ((r:num->(A)recspace) (n:num))
               (y:B) /\
               (Z:(A)recspace->B->bool) ((r:num->(A)recspace) (n:num))
               (x':B)
               ==> (y:B) = (x':B))
          ==> (!(n:num).
                   ?(y:B).
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       (y:B))
          ==> (?!(y:B).
                   (Z:(A)recspace->B->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace))
                   (y:B)) [12]
          proof
            assume !(n:num) (y:B) (x':B).
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       (y:B) /\
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       (x':B)
                       ==> (y:B) = (x':B) [13];
            !(y:num->B).
                (!(n:num).
                     (Z:(A)recspace->B->bool)
                     ((r:num->(A)recspace) (n:num))
                     ((y:num->B) (n:num)))
                ==> (?!(y':B).
                         (Z:(A)recspace->B->bool)
                         ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                          (c:num)
                          (i:A)
                         (r:num->(A)recspace))
                         (y':B)) [14]
            proof
              let y be num->B;
              assume !(n:num).
                         (Z:(A)recspace->B->bool)
                         ((r:num->(A)recspace) (n:num))
                         ((y:num->B) (n:num)) [15];
              (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
              (i:A)
              (r:num->(A)recspace)
              (y:num->B) =
              (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
              (i:A)
              (r:num->(A)recspace)
              (y:num->B) /\
              (!(n:num).
                   (Z:(A)recspace->B->bool)
                   ((r:num->(A)recspace) (n:num))
                   ((y:num->B) (n:num))) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,7,13,15;
              ?(y':num->B).
                  (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                  (i:A)
                  (r:num->(A)recspace)
                  (y:num->B) =
                  (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                  (i:A)
                  (r:num->(A)recspace)
                  (y':num->B) /\
                  (!(n:num).
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       ((y':num->B) (n:num))) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num->B")),5,4,8,7,13,15,16;
              ?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                  (c:num) = (c':num) /\
                  (i:A) = (i':A) /\
                  (r:num->(A)recspace) = (r':num->(A)recspace) /\
                  (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                  (i:A)
                  (r:num->(A)recspace)
                  (y:num->B) =
                  (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c':num)
                  (i':A)
                  (r':num->(A)recspace)
                  (y':num->B) /\
                  (!(n:num).
                       (Z:(A)recspace->B->bool)
                       ((r':num->(A)recspace) (n:num))
                       ((y':num->B) (n:num))) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; RIGHT_EXISTS_AND_THM]),5,4,8,7,13,15,17;
              (CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num)
              (i:A)
              (r:num->(A)recspace) =
              (BOTTOM:(A)recspace) /\
              (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
              (i:A)
              (r:num->(A)recspace)
              (y:num->B) =
              (b:B) \/
              (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                   (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                   (c:num)
                   (i:A)
                   (r:num->(A)recspace) =
                   (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                   (c':num)
                   (i':A)
                   (r':num->(A)recspace) /\
                   (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                   (i:A)
                   (r:num->(A)recspace)
                   (y:num->B) =
                   (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                   (c':num)
                   (i':A)
                   (r':num->(A)recspace)
                   (y':num->B) /\
                   (!(n:num).
                        (Z:(A)recspace->B->bool)
                        ((r':num->(A)recspace) (n:num))
                        ((y':num->B) (n:num)))) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONSTR_BOT; CONSTR_INJ; GSYM CONJ_ASSOC]),5,4,8,7,13,15,18;
              ?(y:B).
                  (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                  (c:num)
                  (i:A)
                  (r:num->(A)recspace) =
                  (BOTTOM:(A)recspace) /\
                  (y:B) = (b:B) \/
                  (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                       (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace) =
                       (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                       (c':num)
                       (i':A)
                       (r':num->(A)recspace) /\
                       (y:B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c':num)
                       (i':A)
                       (r':num->(A)recspace)
                       (y':num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r':num->(A)recspace) (n:num))
                            ((y':num->B) (n:num)))) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(Fn:num->A->(num->(A)recspace)->(num->B)->B) c i r y")),5,4,8,7,13,15,19;
              !(y''':num->B) (y'':num->B) (y':B) (x':B).
                  (!(n:num).
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       ((y''':num->B) (n:num)))
                  ==> (x':B) =
                      (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace)
                      (y''':num->B)
                  ==> (!(n:num).
                           (Z:(A)recspace->B->bool)
                           ((r:num->(A)recspace) (n:num))
                           ((y'':num->B) (n:num)))
                  ==> (y':B) =
                      (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                      (c:num)
                      (i:A)
                      (r:num->(A)recspace)
                      (y'':num->B)
                  ==> (y':B) = (x':B) [21]
              proof
                let y''' y'' be num->B;
                let y' x' be B;
                assume !(n:num).
                           (Z:(A)recspace->B->bool)
                           ((r:num->(A)recspace) (n:num))
                           ((y''':num->B) (n:num)) [22];
                assume (x':B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace)
                       (y''':num->B) [23];
                assume !(n:num).
                           (Z:(A)recspace->B->bool)
                           ((r:num->(A)recspace) (n:num))
                           ((y'':num->B) (n:num)) [24];
                assume (y':B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                       (i:A)
                       (r:num->(A)recspace)
                       (y'':num->B) [25];
                !(w:num). (y'':num->B) (w:num) = (y''':num->B) (w:num) [26]
                proof
                  let w be num;
                  (Z:(A)recspace->B->bool)
                  ((r:num->(A)recspace) (w:num))
                  ((y'':num->B) (w:num)) /\
                  (Z:(A)recspace->B->bool)
                  ((r:num->(A)recspace) (w:num))
                  ((y''':num->B) (w:num)) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,7,13,15,25,24,23,22;
                  ?(n:num).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y'':num->B) (w:num)) /\
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      ((y''':num->B) (w:num)) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "w:num")),5,4,8,7,13,15,25,24,23,22,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,8,7,13,15,25,24,23,22,28;
                !(x:num). (y'':num->B) (x:num) = (y''':num->B) (x:num) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),5,4,8,7,13,15,25,24,23,22,26;
                (y'':num->B) = (y''':num->B) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),5,4,8,7,13,15,25,24,23,22,29;
                (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                (i:A)
                (r:num->(A)recspace)
                (y'':num->B) =
                (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
                (i:A)
                (r:num->(A)recspace)
                (y''':num->B) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT AP_TERM_TAC),5,4,8,7,13,15,25,24,23,22,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,7,13,15,25,24,23,22,31;
              !(y:B) (x':B).
                  (?(y':num->B).
                       (y:B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace)
                       (y':num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r:num->(A)recspace) (n:num))
                            ((y':num->B) (n:num)))) /\
                  (?(y':num->B).
                       (x':B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c:num)
                       (i:A)
                       (r:num->(A)recspace)
                       (y':num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r:num->(A)recspace) (n:num))
                            ((y':num->B) (n:num))))
                  ==> (y:B) = (x':B) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,8,7,13,15,21;
              !(y:B) (x':B).
                  (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                       (c:num) = (c':num) /\
                       (i:A) = (i':A) /\
                       (r:num->(A)recspace) = (r':num->(A)recspace) /\
                       (y:B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c':num)
                       (i':A)
                       (r':num->(A)recspace)
                       (y':num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r':num->(A)recspace) (n:num))
                            ((y':num->B) (n:num)))) /\
                  (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                       (c:num) = (c':num) /\
                       (i:A) = (i':A) /\
                       (r:num->(A)recspace) = (r':num->(A)recspace) /\
                       (x':B) =
                       (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                       (c':num)
                       (i':A)
                       (r':num->(A)recspace)
                       (y':num->B) /\
                       (!(n:num).
                            (Z:(A)recspace->B->bool)
                            ((r':num->(A)recspace) (n:num))
                            ((y':num->B) (n:num))))
                  ==> (y:B) = (x':B) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; RIGHT_EXISTS_AND_THM]),5,4,8,7,13,15,32;
              !(y:B) (x':B).
                  ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                   (c:num)
                   (i:A)
                   (r:num->(A)recspace) =
                   (BOTTOM:(A)recspace) /\
                   (y:B) = (b:B) \/
                   (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c:num)
                        (i:A)
                        (r:num->(A)recspace) =
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace) /\
                        (y:B) =
                        (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace)
                        (y':num->B) /\
                        (!(n:num).
                             (Z:(A)recspace->B->bool)
                             ((r':num->(A)recspace) (n:num))
                             ((y':num->B) (n:num))))) /\
                  ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                   (c:num)
                   (i:A)
                   (r:num->(A)recspace) =
                   (BOTTOM:(A)recspace) /\
                   (x':B) = (b:B) \/
                   (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c:num)
                        (i:A)
                        (r:num->(A)recspace) =
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace) /\
                        (x':B) =
                        (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace)
                        (y':num->B) /\
                        (!(n:num).
                             (Z:(A)recspace->B->bool)
                             ((r':num->(A)recspace) (n:num))
                             ((y':num->B) (n:num)))))
                  ==> (y:B) = (x':B) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONSTR_BOT; CONSTR_INJ; GSYM CONJ_ASSOC]),5,4,8,7,13,15,33;
              (?(y:B).
                   (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                   (c:num)
                   (i:A)
                   (r:num->(A)recspace) =
                   (BOTTOM:(A)recspace) /\
                   (y:B) = (b:B) \/
                   (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c:num)
                        (i:A)
                        (r:num->(A)recspace) =
                        (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace) /\
                        (y:B) =
                        (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                        (c':num)
                        (i':A)
                        (r':num->(A)recspace)
                        (y':num->B) /\
                        (!(n:num).
                             (Z:(A)recspace->B->bool)
                             ((r':num->(A)recspace) (n:num))
                             ((y':num->B) (n:num))))) /\
              (!(y:B) (x':B).
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                    (r:num->(A)recspace) =
                    (BOTTOM:(A)recspace) /\
                    (y:B) = (b:B) \/
                    (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                         (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace) =
                         (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c':num)
                         (i':A)
                         (r':num->(A)recspace) /\
                         (y:B) =
                         (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                         (c':num)
                         (i':A)
                         (r':num->(A)recspace)
                         (y':num->B) /\
                         (!(n:num).
                              (Z:(A)recspace->B->bool)
                              ((r':num->(A)recspace) (n:num))
                              ((y':num->B) (n:num))))) /\
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                    (r:num->(A)recspace) =
                    (BOTTOM:(A)recspace) /\
                    (x':B) = (b:B) \/
                    (?(c':num) (i':A) (r':num->(A)recspace) (y':num->B).
                         (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace) =
                         (CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                         (c':num)
                         (i':A)
                         (r':num->(A)recspace) /\
                         (x':B) =
                         (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                         (c':num)
                         (i':A)
                         (r':num->(A)recspace)
                         (y':num->B) /\
                         (!(n:num).
                              (Z:(A)recspace->B->bool)
                              ((r':num->(A)recspace) (n:num))
                              ((y':num->B) (n:num)))))
                   ==> (y:B) = (x':B)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,7,13,15,20,34;
              (?(y:B).
                   (Z:(A)recspace->B->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace))
                   (y:B)) /\
              (!(y:B) (x':B).
                   (Z:(A)recspace->B->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace))
                   (y:B) /\
                   (Z:(A)recspace->B->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace))
                   (x':B)
                   ==> (y:B) = (x':B)) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> CHANGED_TAC (ONCE_REWRITE_TAC [GSYM th]))),5,4,8,7,13,15,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),5,4,8,7,13,15,36;
            (?(y:num->B).
                 !(n:num).
                     (Z:(A)recspace->B->bool)
                     ((r:num->(A)recspace) (n:num))
                     ((y:num->B) (n:num)))
            ==> (?!(y:B).
                     (Z:(A)recspace->B->bool)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace))
                     (y:B)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num->B") ASSUME_TAC)),5,4,8,7,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [SKOLEM_THM]))),5,4,8,7,13,37;
          (!(n:num).
               ?(y:B).
                   (Z:(A)recspace->B->bool)
                   ((r:num->(A)recspace) (n:num))
                   (y:B)) /\
          (!(n:num) (y:B) (x':B).
               (Z:(A)recspace->B->bool) ((r:num->(A)recspace) (n:num))
               (y:B) /\
               (Z:(A)recspace->B->bool) ((r:num->(A)recspace) (n:num))
               (x':B)
               ==> (y:B) = (x':B))
          ==> (?!(y:B).
                   (Z:(A)recspace->B->bool)
                   ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                    (c:num)
                    (i:A)
                   (r:num->(A)recspace))
                   (y:B)) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),5,4,8,7,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [EXISTS_UNIQUE_THM; FORALL_AND_THM]))),5,4,8,7,38;
        (?!(y:B). (Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (y:B)) /\
        (!(c:num) (i:A) (r:num->(A)recspace).
             (!(n:num).
                  ?!(y:B).
                      (Z:(A)recspace->B->bool)
                      ((r:num->(A)recspace) (n:num))
                      (y:B))
             ==> (?!(y:B).
                      (Z:(A)recspace->B->bool)
                      ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                       (c:num)
                       (i:A)
                      (r:num->(A)recspace))
                      (y:B))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,7,10,11;
        ((?!(y:B). (Z:(A)recspace->B->bool) (BOTTOM:(A)recspace) (y:B)) /\
         (!(c:num) (i:A) (r:num->(A)recspace).
              (!(n:num).
                   ?!(y:B).
                       (Z:(A)recspace->B->bool)
                       ((r:num->(A)recspace) (n:num))
                       (y:B))
              ==> (?!(y:B).
                       (Z:(A)recspace->B->bool)
                       ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                        (c:num)
                        (i:A)
                       (r:num->(A)recspace))
                       (y:B)))
         ==> (!(x:(A)recspace).
                  ?!(y:B).
                      (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B)))
        ==> (!(x:(A)recspace).
                 ?!(y:B).
                     (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B)) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,8,7,39;
        !(x:(A)recspace).
            ?!(y:B). (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (W ((o) ((o) MP_TAC (PART_MATCH rand CONSTR_IND)) snd)),5,4,8,7,40;
        !(fn:(A)recspace->B).
            (!(x:(A)recspace) (y:B).
                 ((fn:(A)recspace->B) (x:(A)recspace) = (y:B)) =
                 (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B))
            ==> (?(f:(A)recspace->B).
                     !(c:num) (i:A) (r:num->(A)recspace).
                         (f:(A)recspace->B)
                         ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                          (c:num)
                          (i:A)
                         (r:num->(A)recspace)) =
                         (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                         (c:num)
                         (i:A)
                         (r:num->(A)recspace)
                         (\(n:num).
                              (f:(A)recspace->B)
                              ((r:num->(A)recspace) (n:num)))) [42]
        proof
          let fn be (A)recspace->B;
          assume !(x:(A)recspace) (y:B).
                     ((fn:(A)recspace->B) (x:(A)recspace) = (y:B)) =
                     (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B) [43];
          !(c:num) (i:A) (r:num->(A)recspace).
              (Z:(A)recspace->B->bool)
              ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num)
               (i:A)
              (r:num->(A)recspace))
              ((Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
               (i:A)
               (r:num->(A)recspace)
              (\(n:num).
                   (fn:(A)recspace->B) ((r:num->(A)recspace) (n:num)))) [44]
          proof
            let c be num;
            let i be A;
            let r be num->(A)recspace;
            !(n:num).
                (Z:(A)recspace->B->bool) ((r:num->(A)recspace) (n:num))
                ((\(n':num).
                      (fn:(A)recspace->B)
                      ((r:num->(A)recspace) (n':num)))
                (n:num)) [45]
            proof
              let n be num;
              (fn:(A)recspace->B) ((r:num->(A)recspace) (n:num)) =
              (\(n':num).
                   (fn:(A)recspace->B) ((r:num->(A)recspace) (n':num)))
              (n:num) [46]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [BETA_THM]),5,4,8,7,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),5,4,8,7,43,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,8,7,43,45;
          !(c:num) (i:A) (r:num->(A)recspace).
              (fn:(A)recspace->B)
              ((CONSTR:num->A->(num->(A)recspace)->(A)recspace) (c:num)
               (i:A)
              (r:num->(A)recspace)) =
              (Fn:num->A->(num->(A)recspace)->(num->B)->B) (c:num)
              (i:A)
              (r:num->(A)recspace)
              (\(n:num).
                   (fn:(A)recspace->B) ((r:num->(A)recspace) (n:num))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,7,43,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "fn:(A)recspace->B")),5,4,8,7,43,47;
        (?(f:(A)recspace->B).
             !(x:(A)recspace) (y:B).
                 (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B) =
                 (f:(A)recspace->B) (x:(A)recspace) =
                 (y:B))
        ==> (?(f:(A)recspace->B).
                 !(c:num) (i:A) (r:num->(A)recspace).
                     (f:(A)recspace->B)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace)) =
                     (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                     (c:num)
                     (i:A)
                     (r:num->(A)recspace)
                     (\(n:num).
                          (f:(A)recspace->B)
                          ((r:num->(A)recspace) (n:num)))) [48]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "fn:(A)recspace->B") ((o) ASSUME_TAC GSYM))),5,4,8,7,42;
        (!(x:(A)recspace).
             ?!(y:B). (Z:(A)recspace->B->bool) (x:(A)recspace) (y:B))
        ==> (?(f:(A)recspace->B).
                 !(c:num) (i:A) (r:num->(A)recspace).
                     (f:(A)recspace->B)
                     ((CONSTR:num->A->(num->(A)recspace)->(A)recspace)
                      (c:num)
                      (i:A)
                     (r:num->(A)recspace)) =
                     (Fn:num->A->(num->(A)recspace)->(num->B)->B)
                     (c:num)
                     (i:A)
                     (r:num->(A)recspace)
                     (\(n:num).
                          (f:(A)recspace->B)
                          ((r:num->(A)recspace) (n:num)))) [49]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNIQUE_SKOLEM_ALT]),5,4,8,7,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. ?!y. (Z:(A)recspace->B->bool) x y") MP_TAC),5,4,8,7,41,49;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC GSYM))),5,4,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 ((o) MP_TAC prove_inductive_relations_exist
  (parse_term
     "(Z:(A)recspace->B->bool) BOTTOM b /\\\n     (!c i r y. (!n. Z (r n) (y n)) ==> Z (CONSTR c i r) (Fn c i r y))")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The following is useful for coding up functions casewise.                 *)
(* ------------------------------------------------------------------------- *)

let FCONS = new_recursive_definition num_RECURSION
 `(!a f. FCONS (a:A) f 0 = a) /\
  (!a f n. FCONS (a:A) f (SUC n) = f n)`;;

let FCONS_UNDO = Miz3_inline.prove
 (`!f:num->A. f = FCONS (f 0) (f o SUC)`,
  ("@binding:ind_types.ml:289:4:FCONS_UNDO:0", {miz|!(f:num->A).
    (f:num->A) =
    (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
    ((f:num->A) o (SUC:num->num)) [1]
proof
  let f be num->A;
  (f:num->A) 0 =
  (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
  ((f:num->A) o (SUC:num->num))
  0 [2] by REWRITE_TAC [FCONS; o_THM];
  !(x:num).
      (f:num->A) (x:num) =
      (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
      ((f:num->A) o (SUC:num->num))
      (x:num)
      ==> (f:num->A) ((SUC:num->num) (x:num)) =
          (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
          ((f:num->A) o (SUC:num->num))
          ((SUC:num->num) (x:num)) [3]
  proof
    let x be num;
    assume (f:num->A) (x:num) =
           (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
           ((f:num->A) o (SUC:num->num))
           (x:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FCONS; o_THM]),4;
  !(x:num).
      (f:num->A) (x:num) =
      (FCONS:A->(num->A)->num->A) ((f:num->A) 0)
      ((f:num->A) o (SUC:num->num))
      (x:num) [5] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),5;
|miz}));;

let FNIL = new_definition
  `FNIL (n:num) = @x:A. T`;;

(* ------------------------------------------------------------------------- *)
(* The initial mutual type definition function, with a type-restricted       *)
(* recursion theorem.                                                        *)
(* ------------------------------------------------------------------------- *)

let define_type_raw =

  (* ----------------------------------------------------------------------- *)
  (* Handy utility to produce "SUC o SUC o SUC ..." form of numeral.         *)
  (* ----------------------------------------------------------------------- *)

  let sucivate =
    let zero = `0` and suc = `SUC` in
    fun n -> funpow n (curry mk_comb suc) zero in

  (* ----------------------------------------------------------------------- *)
  (* Eliminate local "definitions" in hyps.                                  *)
  (* ----------------------------------------------------------------------- *)


  let SCRUB_EQUATION eq (th,insts) = (*HA*)
    let eq' = itlist subst (map (fun t -> [t]) insts) eq in
    let l,r = dest_eq eq' in
    (MP (INST [r,l] (DISCH eq' th)) (REFL r),(r,l)::insts) in

  (* ----------------------------------------------------------------------- *)
  (* Proves existence of model (inductively); use pseudo-constructors.       *)
  (*                                                                         *)
  (* Returns suitable definitions of constructors in terms of CONSTR, and    *)
  (* the rule and induction theorems from the inductive relation package.    *)
  (* ----------------------------------------------------------------------- *)

  let justify_inductive_type_model =
    let t_tm = `T` and n_tm = `n:num` and beps_tm = `@x:bool. T` in
    let rec munion s1 s2 =
      if s1 = [] then s2 else
      let h1 = hd s1
      and s1' = tl s1 in
      try let _,s2' = remove (fun h2 -> h2 = h1) s2 in h1::(munion s1' s2')
      with Failure _ -> h1::(munion s1' s2) in
    fun def ->
      let newtys,rights = unzip def in
      let tyargls = itlist ((@) o map snd) rights [] in
      let alltys = itlist (munion o C subtract newtys) tyargls [] in
      let epstms = map (fun ty -> mk_select(mk_var("v",ty),t_tm)) alltys in
      let pty =
        try end_itlist (fun ty1 ty2 -> mk_type("prod",[ty1;ty2])) alltys
        with Failure _ -> bool_ty in
      let recty = mk_type("recspace",[pty]) in
      let constr = mk_const("CONSTR",[pty,aty]) in
      let fcons = mk_const("FCONS",[recty,aty]) in
      let bot = mk_const("BOTTOM",[pty,aty]) in
      let bottail = mk_abs(n_tm,bot) in
      let mk_constructor n (cname,cargs) =
        let ttys = map (fun ty -> if mem ty newtys then recty else ty) cargs in
        let args = make_args "a" [] ttys in
        let rargs,iargs = partition (fun t -> type_of t = recty) args in
        let rec mk_injector epstms alltys iargs =
          if alltys = [] then [] else
          let ty = hd alltys in
          try let a,iargs' = remove (fun t -> type_of t = ty) iargs in
              a::(mk_injector (tl epstms) (tl alltys) iargs')
          with Failure _ ->
              (hd epstms)::(mk_injector (tl epstms) (tl alltys) iargs) in
        let iarg =
          try end_itlist (curry mk_pair) (mk_injector epstms alltys iargs)
          with Failure _ -> beps_tm in
        let rarg = itlist (mk_binop fcons) rargs bottail in
      let conty = itlist mk_fun_ty (map type_of args) recty in
      let condef = list_mk_comb(constr,[sucivate n; iarg; rarg]) in
      mk_eq(mk_var(cname,conty),list_mk_abs(args,condef)) in
    let rec mk_constructors n rights =
      if rights = [] then [] else
      (mk_constructor n (hd rights))::(mk_constructors (n + 1) (tl rights)) in
    let condefs = mk_constructors 0 (itlist (@) rights []) in
    let conths = map ASSUME condefs in
    let predty = mk_fun_ty recty bool_ty in
    let edefs = itlist (fun (x,l) acc -> map (fun t -> x,t) l @ acc) def [] in
    let idefs = map2 (fun (r,(_,atys)) def -> (r,atys),def) edefs condefs in
    let mk_rule ((r,a),condef) =
      let left,right = dest_eq condef in
      let args,bod = strip_abs right in
      let lapp = list_mk_comb(left,args) in
      let conds = itlist2
        (fun arg argty sofar ->
          if mem argty newtys then
            mk_comb(mk_var(dest_vartype argty,predty),arg)::sofar
          else sofar) args a [] in
      let conc = mk_comb(mk_var(dest_vartype r,predty),lapp) in
      let rule = if conds = [] then conc
                 else mk_imp(list_mk_conj conds,conc) in
      list_mk_forall(args,rule) in
    let rules = list_mk_conj (map mk_rule idefs) in
    let th0 = derive_nonschematic_inductive_relations rules in
    let th1 = prove_monotonicity_hyps th0 in
    let th2a,th2bc = CONJ_PAIR th1 in
    let th2b = CONJUNCT1 th2bc in
    conths,th2a,th2b in

  (* ----------------------------------------------------------------------- *)
  (* Shows that the predicates defined by the rules are all nonempty.        *)
  (* (This could be done much more efficiently/cleverly, but it's OK.)       *)
  (* ----------------------------------------------------------------------- *)

  let prove_model_inhabitation rth =
    let srules = map SPEC_ALL (CONJUNCTS rth) in
    let imps,bases = partition (is_imp o concl) srules in
    let concs = map concl bases @ map (rand o concl) imps in
    let preds = setify (map (repeat rator) concs) in
    let rec exhaust_inhabitations ths sofar =
      let dunnit = setify(map (fst o strip_comb o concl) sofar) in
      let useful = filter
        (fun th -> not (mem (fst(strip_comb(rand(concl th)))) dunnit)) ths in
      if useful = [] then sofar else
      let follow_horn thm =
        let preds = map (fst o strip_comb) (conjuncts(lhand(concl thm))) in
        let asms = map
          (fun p -> find (fun th -> fst(strip_comb(concl th)) = p) sofar)
          preds in
        MATCH_MP thm (end_itlist CONJ asms) in
      let newth = tryfind follow_horn useful in
      exhaust_inhabitations ths (newth::sofar) in
    let ithms = exhaust_inhabitations imps bases in
    let exths = map
      (fun p -> find (fun th -> fst(strip_comb(concl th)) = p) ithms) preds in
    exths in

  (* ----------------------------------------------------------------------- *)
  (* Makes a type definition for one of the defined subsets.                 *)
  (* ----------------------------------------------------------------------- *)

  let define_inductive_type cdefs exth =
    let extm = concl exth in
    let epred = fst(strip_comb extm) in
    let ename = fst(dest_var epred) in
    let th1 = ASSUME (find (fun eq -> lhand eq = epred) (hyp exth)) in
    let th2 = TRANS th1 (SUBS_CONV cdefs (rand(concl th1))) in
    let th3 = EQ_MP (AP_THM th2 (rand extm)) exth in
    let th4,_ = itlist SCRUB_EQUATION (hyp th3) (th3,[]) in
    let mkname = "_mk_"^ename and destname = "_dest_"^ename in
    let bij1,bij2 = new_basic_type_definition ename (mkname,destname) th4 in
    let bij2a = AP_THM th2 (rand(rand(concl bij2))) in
    let bij2b = TRANS bij2a bij2 in
    bij1,bij2b in

  (* ----------------------------------------------------------------------- *)
  (* Defines a type constructor corresponding to current pseudo-constructor. *)
  (* ----------------------------------------------------------------------- *)

  let define_inductive_type_constructor defs consindex th =
    let avs,bod = strip_forall(concl th) in
    let asms,conc =
      if is_imp bod then conjuncts(lhand bod),rand bod else [],bod in
    let asmlist = map dest_comb asms in
    let cpred,cterm = dest_comb conc in
    let oldcon,oldargs = strip_comb cterm in
    let modify_arg v =
      try let dest = snd(assoc (rev_assoc v asmlist) consindex) in
          let ty' = hd(snd(dest_type(type_of dest))) in
          let v' = mk_var(fst(dest_var v),ty') in
          mk_comb(dest,v'),v'
      with Failure _ -> v,v in
    let newrights,newargs = unzip(map modify_arg oldargs) in
    let retmk = fst(assoc cpred consindex) in
    let defbod = mk_comb(retmk,list_mk_comb(oldcon,newrights)) in
    let defrt = list_mk_abs(newargs,defbod) in
    let expth = find (fun th -> lhand(concl th) = oldcon) defs in
    let rexpth = SUBS_CONV [expth] defrt in
    let deflf = mk_var(fst(dest_var oldcon),type_of defrt) in
    let defth = new_definition(mk_eq(deflf,rand(concl rexpth))) in
    TRANS defth (SYM rexpth) in

  (* ----------------------------------------------------------------------- *)
  (* Instantiate the induction theorem on the representatives to transfer    *)
  (* it to the new type(s). Uses "\x. rep-pred(x) /\ P(mk x)" for "P".       *)
  (* ----------------------------------------------------------------------- *)

  let instantiate_induction_theorem consindex ith =
    let avs,bod = strip_forall(concl ith) in
    let corlist = map((repeat rator F_F repeat rator) o dest_imp o body o rand)
      (conjuncts(rand bod)) in
    let consindex' = map (fun v -> let w = rev_assoc v corlist in
                                   w,assoc w consindex) avs in
    let recty = (hd o snd o dest_type o type_of o fst o snd o hd) consindex in
    let newtys = map (hd o snd o dest_type o type_of o snd o snd) consindex' in
    let ptypes = map (C mk_fun_ty bool_ty) newtys in
    let preds = make_args "P" [] ptypes in
    let args = make_args "x" [] (map (K recty) preds) in
    let lambs = map2 (fun (r,(m,d)) (p,a) ->
                       mk_abs(a,mk_conj(mk_comb(r,a),mk_comb(p,mk_comb(m,a)))))
                     consindex' (zip preds args) in
    SPECL lambs ith in

  (* ----------------------------------------------------------------------- *)
  (* Reduce a single clause of the postulated induction theorem (old_ver) ba *)
  (* to the kind wanted for the new type (new_ver); |- new_ver ==> old_ver   *)
  (* ----------------------------------------------------------------------- *)

  let pullback_induction_clause tybijpairs conthms =
    let PRERULE = GEN_REWRITE_RULE (funpow 3 RAND_CONV) (map SYM conthms) in
    let IPRULE = SYM o GEN_REWRITE_RULE I (map snd tybijpairs) in
    fun rthm tm ->
      let avs,bimp = strip_forall tm in
      if is_imp bimp then
        let ant,con = dest_imp bimp in
        let ths = map (CONV_RULE BETA_CONV) (CONJUNCTS (ASSUME ant)) in
        let tths,pths = unzip (map CONJ_PAIR ths) in
        let tth = MATCH_MP (SPEC_ALL rthm) (end_itlist CONJ tths) in
        let mths = map IPRULE (tth::tths) in
        let conth1 = BETA_CONV con in
        let contm1 = rand(concl conth1) in
        let conth2 = TRANS conth1
          (AP_TERM (rator contm1) (SUBS_CONV (tl mths) (rand contm1))) in
        let conth3 = PRERULE conth2 in
        let lctms = map concl pths in
        let asmin = mk_imp(list_mk_conj lctms,rand(rand(concl conth3))) in
        let argsin = map rand (conjuncts(lhand asmin)) in
        let argsgen =
          map (fun tm -> mk_var(fst(dest_var(rand tm)),type_of tm)) argsin in
        let asmgen = subst (zip argsgen argsin) asmin in
        let asmquant =
          list_mk_forall(snd(strip_comb(rand(rand asmgen))),asmgen) in
        let th1 = INST (zip argsin argsgen) (SPEC_ALL (ASSUME asmquant)) in
        let th2 = MP th1 (end_itlist CONJ pths) in
        let th3 = EQ_MP (SYM conth3) (CONJ tth th2) in
        DISCH asmquant (GENL avs (DISCH ant th3))
      else
        let con = bimp in
        let conth2 = BETA_CONV con in
        let tth = PART_MATCH I rthm (lhand(rand(concl conth2))) in
        let conth3 = PRERULE conth2 in
        let asmgen = rand(rand(concl conth3)) in
        let asmquant = list_mk_forall(snd(strip_comb(rand asmgen)),asmgen) in
        let th2 = SPEC_ALL (ASSUME asmquant) in
        let th3 = EQ_MP (SYM conth3) (CONJ tth th2) in
        DISCH asmquant (GENL avs th3) in

  (* ----------------------------------------------------------------------- *)
  (* Finish off a consequence of the induction theorem.                      *)
  (* ----------------------------------------------------------------------- *)

  let finish_induction_conclusion consindex tybijpairs =
    let tybij1,tybij2 = unzip tybijpairs in
    let PRERULE =
      GEN_REWRITE_RULE (LAND_CONV o LAND_CONV o RAND_CONV) tybij1 o
      GEN_REWRITE_RULE LAND_CONV tybij2
    and FINRULE = GEN_REWRITE_RULE RAND_CONV tybij1 in
    fun th ->
      let av,bimp = dest_forall(concl th) in
      let pv = lhand(body(rator(rand bimp))) in
      let p,v = dest_comb pv in
      let mk,dest = assoc p consindex in
      let ty = hd(snd(dest_type(type_of dest))) in
      let v' = mk_var(fst(dest_var v),ty) in
      let dv = mk_comb(dest,v') in
      let th1 = PRERULE (SPEC dv th) in
      let th2 = MP th1 (REFL (rand(lhand(concl th1)))) in
      let th3 = CONV_RULE BETA_CONV th2 in
      GEN v' (FINRULE (CONJUNCT2 th3)) in

  (* ----------------------------------------------------------------------- *)
  (* Derive the induction theorem.                                           *)
  (* ----------------------------------------------------------------------- *)

  let derive_induction_theorem consindex tybijpairs conthms iith rth =
    let bths = map2
      (pullback_induction_clause tybijpairs conthms)
      (CONJUNCTS rth) (conjuncts(lhand(concl iith))) in
    let asm = list_mk_conj(map (lhand o concl) bths) in
    let ths = map2 MP bths (CONJUNCTS (ASSUME asm)) in
    let th1 = MP iith (end_itlist CONJ ths) in
    let th2 = end_itlist CONJ (map
      (finish_induction_conclusion consindex tybijpairs) (CONJUNCTS th1)) in
    let th3 = DISCH asm th2 in
    let preds = map (rator o body o rand) (conjuncts(rand(concl th3))) in
    let th4 = GENL preds th3 in
    let pasms = filter (C mem (map fst consindex) o lhand) (hyp th4) in
    let th5 = itlist DISCH pasms th4 in
    let th6,_ = itlist SCRUB_EQUATION (hyp th5) (th5,[]) in
    let th7 = UNDISCH_ALL th6 in
    fst (itlist SCRUB_EQUATION (hyp th7) (th7,[])) in

  (* ----------------------------------------------------------------------- *)
  (* Create the recursive functions and eliminate pseudo-constructors.       *)
  (* (These are kept just long enough to derive the key property.)           *)
  (* ----------------------------------------------------------------------- *)

  let create_recursive_functions tybijpairs consindex conthms rth =
    let domtys = map (hd o snd o dest_type o type_of o snd o snd) consindex in
    let recty = (hd o snd o dest_type o type_of o fst o snd o hd) consindex in
    let ranty = mk_vartype "Z" in
    let fn = mk_var("fn",mk_fun_ty recty ranty)
    and fns = make_args "fn" [] (map (C mk_fun_ty ranty) domtys) in
    let args = make_args "a" [] domtys in
    let rights = map2 (fun (_,(_,d)) a -> mk_abs(a,mk_comb(fn,mk_comb(d,a))))
      consindex args in
    let eqs = map2 (curry mk_eq) fns rights in
    let fdefs = map ASSUME eqs in
    let fxths1 = map (fun th1 -> tryfind (fun th2 -> MK_COMB(th2,th1)) fdefs)
      conthms in
    let fxths2 = map (fun th -> TRANS th (BETA_CONV (rand(concl th)))) fxths1 in
    let mk_tybijcons (th1,th2) =
      let th3 = INST [rand(lhand(concl th1)),rand(lhand(concl th2))] th2 in
      let th4 = AP_TERM (rator(lhand(rand(concl th2)))) th1 in
      EQ_MP (SYM th3) th4 in
    let SCONV = GEN_REWRITE_CONV I (map mk_tybijcons tybijpairs)
    and ERULE = GEN_REWRITE_RULE I (map snd tybijpairs) in
    let simplify_fxthm rthm fxth =
      let pat = funpow 4 rand (concl fxth) in
      if is_imp(repeat (snd o dest_forall) (concl rthm)) then
        let th1 = PART_MATCH (rand o rand) rthm pat in
        let tms1 = conjuncts(lhand(concl th1)) in
        let ths2 = map (fun t -> EQ_MP (SYM(SCONV t)) TRUTH) tms1 in
        ERULE (MP th1 (end_itlist CONJ ths2))
      else
        ERULE (PART_MATCH rand rthm pat) in
    let fxths3 = map2 simplify_fxthm (CONJUNCTS rth) fxths2 in
    let fxths4 = map2 (fun th1 -> TRANS th1 o AP_TERM fn) fxths2 fxths3 in
    let cleanup_fxthm cth fxth =
      let tms = snd(strip_comb(rand(rand(concl fxth)))) in
      let kth = RIGHT_BETAS tms (ASSUME (hd(hyp cth))) in
      TRANS fxth (AP_TERM fn kth) in
    let fxth5 = end_itlist CONJ (map2 cleanup_fxthm conthms fxths4) in
    let pasms = filter (C mem (map fst consindex) o lhand) (hyp fxth5) in
    let fxth6 = itlist DISCH pasms fxth5 in
    let fxth7,_ =
      itlist SCRUB_EQUATION (itlist (union o hyp) conthms []) (fxth6,[]) in
    let fxth8 = UNDISCH_ALL fxth7 in
    fst (itlist SCRUB_EQUATION (subtract (hyp fxth8) eqs) (fxth8,[])) in

  (* ----------------------------------------------------------------------- *)
  (* Create a function for recursion clause.                                 *)
  (* ----------------------------------------------------------------------- *)

  let create_recursion_iso_constructor =
    let s = `s:num->Z` in
    let zty = `:Z` in
    let numty = `:num` in
    let rec extract_arg tup v =
      if v = tup then REFL tup else
      let t1,t2 = dest_pair tup in
      let PAIR_th = ISPECL [t1;t2] (if free_in v t1 then FST else SND) in
      let tup' = rand(concl PAIR_th) in
      if tup' = v then PAIR_th else
      let th = extract_arg (rand(concl PAIR_th)) v in
      SUBS[SYM PAIR_th] th in
    fun consindex ->
      let recty = hd(snd(dest_type(type_of(fst(hd consindex))))) in
      let domty = hd(snd(dest_type recty)) in
      let i = mk_var("i",domty)
      and r = mk_var("r",mk_fun_ty numty recty) in
      let mks = map (fst o snd) consindex in
      let mkindex = map (fun t -> hd(tl(snd(dest_type(type_of t)))),t) mks in
      fun cth ->
        let artms = snd(strip_comb(rand(rand(concl cth)))) in
        let artys = mapfilter (type_of o rand) artms in
        let args,bod = strip_abs(rand(hd(hyp cth))) in
        let ccitm,rtm = dest_comb bod in
        let cctm,itm = dest_comb ccitm in
        let rargs,iargs = partition (C free_in rtm) args in
        let xths = map (extract_arg itm) iargs in
        let cargs' = map (subst [i,itm] o lhand o concl) xths in
        let indices = map sucivate (0--(length rargs - 1)) in
        let rindexed = map (curry mk_comb r) indices in
        let rargs' = map2 (fun a rx -> mk_comb(assoc a mkindex,rx))
            artys rindexed in
        let sargs' = map (curry mk_comb s) indices in
        let allargs = cargs'@ rargs' @ sargs' in
        let funty = itlist (mk_fun_ty o type_of) allargs zty in
        let funname = fst(dest_const(repeat rator (lhand(concl cth))))^"'" in
        let funarg = mk_var(funname,funty) in
        list_mk_abs([i;r;s],list_mk_comb(funarg,allargs)) in

  (* ----------------------------------------------------------------------- *)
  (* Derive the recursion theorem.                                           *)
  (* ----------------------------------------------------------------------- *)

  let derive_recursion_theorem =
    let CCONV = funpow 3 RATOR_CONV (REPEATC (GEN_REWRITE_CONV I [FCONS])) in
    fun tybijpairs consindex conthms rath ->
      let isocons = map (create_recursion_iso_constructor consindex) conthms in
      let ty = type_of(hd isocons) in
      let fcons = mk_const("FCONS",[ty,aty])
      and fnil = mk_const("FNIL",[ty,aty]) in
      let bigfun = itlist (mk_binop fcons) isocons fnil in
      let eth = ISPEC bigfun CONSTR_REC in
      let fn = rator(rand(hd(conjuncts(concl rath)))) in
      let betm = let v,bod = dest_abs(rand(concl eth)) in vsubst[fn,v] bod in
      let LCONV = REWR_CONV (ASSUME betm) in
      let fnths =
        map (fun t -> RIGHT_BETAS [bndvar(rand t)] (ASSUME t)) (hyp rath) in
      let SIMPER = PURE_REWRITE_RULE
        (map SYM fnths @ map fst tybijpairs @ [FST; SND; FCONS; BETA_THM]) in
      let hackdown_rath th =
        let ltm,rtm = dest_eq(concl th) in
        let wargs = snd(strip_comb(rand ltm)) in
        let th1 = TRANS th (LCONV rtm) in
        let th2 = TRANS th1 (CCONV (rand(concl th1))) in
        let th3 = TRANS th2 (funpow 2 RATOR_CONV BETA_CONV (rand(concl th2))) in
        let th4 = TRANS th3 (RATOR_CONV BETA_CONV (rand(concl th3))) in
        let th5 = TRANS th4 (BETA_CONV (rand(concl th4))) in
        GENL wargs (SIMPER th5) in
      let rthm = end_itlist CONJ (map hackdown_rath (CONJUNCTS rath)) in
      let seqs =
        let unseqs = filter is_eq (hyp rthm) in
        let tys = map (hd o snd o dest_type o type_of o snd o snd) consindex in
        map (fun ty -> find
          (fun t -> hd(snd(dest_type(type_of(lhand t)))) = ty) unseqs) tys in
      let rethm = itlist EXISTS_EQUATION seqs rthm in
      let fethm = CHOOSE(fn,eth) rethm in
      let pcons = map (repeat rator o rand o repeat (snd o dest_forall))
        (conjuncts(concl rthm)) in
      GENL pcons fethm in

  (* ----------------------------------------------------------------------- *)
  (* Basic function: returns induction and recursion separately. No parser.  *)
  (* ----------------------------------------------------------------------- *)

  fun def ->
    let defs,rth,ith = justify_inductive_type_model def in
    let neths = prove_model_inhabitation rth in
    let tybijpairs = map (define_inductive_type defs) neths in
    let preds = map (repeat rator o concl) neths in
    let mkdests = map
      (fun (th,_) -> let tm = lhand(concl th) in rator tm,rator(rand tm))
      tybijpairs in
    let consindex = zip preds mkdests in
    let condefs = map (define_inductive_type_constructor defs consindex)
                      (CONJUNCTS rth) in
    let conthms = map
      (fun th -> let args = fst(strip_abs(rand(concl th))) in
                 RIGHT_BETAS args th) condefs in
    let iith = instantiate_induction_theorem consindex ith in
    let fth = derive_induction_theorem consindex tybijpairs conthms iith rth in
    let rath = create_recursive_functions tybijpairs consindex conthms rth in
    let kth = derive_recursion_theorem tybijpairs consindex conthms rath in
    fth,kth;;

(* ------------------------------------------------------------------------- *)
(* Parser to present a nice interface a la Melham.                           *)
(* ------------------------------------------------------------------------- *)

let parse_inductive_type_specification =
  let parse_type_loc src =
    let pty,rst = parse_pretype src in
    type_of_pretype pty,rst in
  let parse_type_conapp src =
    let cn,sps =
     match src with (Ident cn)::sps -> cn,sps
                  | _ -> fail() in
    let tys,rst = many parse_type_loc sps in
    (cn,tys),rst in
  let parse_type_clause src =
    let tn,sps =
      match src with (Ident tn)::sps -> tn,sps
                   | _ -> fail() in
    let tys,rst = (a (Ident "=") ++ listof parse_type_conapp (a (Resword "|"))
                                   "type definition clauses"
                   >> snd) sps in
    (mk_vartype tn,tys),rst in
  let parse_type_definition =
    listof parse_type_clause (a (Resword ";")) "type definition" in
  fun s ->
    let spec,rst = (parse_type_definition o lex o explode) s in
    if rst = [] then spec
    else failwith "parse_inductive_type_specification: junk after def";;

(* ------------------------------------------------------------------------- *)
(* Use this temporary version to define the sum type.                        *)
(* ------------------------------------------------------------------------- *)

let sum_INDUCT,sum_RECURSION =
  define_type_raw (parse_inductive_type_specification "sum = INL A | INR B");;

let OUTL = new_recursive_definition sum_RECURSION
  `OUTL (INL x :A+B) = x`;;

let OUTR = new_recursive_definition sum_RECURSION
  `OUTR (INR y :A+B) = y`;;

(* ------------------------------------------------------------------------- *)
(* Generalize the recursion theorem to multiple domain types.                *)
(* (We needed to use a single type to justify it via a proforma theorem.)    *)
(*                                                                           *)
(* NB! Before this is called nontrivially (i.e. more than one new type)      *)
(*     the type constructor ":sum", used internally, must have been defined. *)
(* ------------------------------------------------------------------------- *)

let define_type_raw =
  let generalize_recursion_theorem =
    let ELIM_OUTCOMBS = GEN_REWRITE_RULE TOP_DEPTH_CONV [OUTL; OUTR] in
    let rec mk_sum tys =
      let k = length tys in
      if k = 1 then hd tys else
      let tys1,tys2 = chop_list (k / 2) tys in
      mk_type("sum",[mk_sum tys1; mk_sum tys2]) in
    let mk_inls =
      let rec mk_inls ty =
        if is_vartype ty then [mk_var("x",ty)] else
        let _,[ty1;ty2] = dest_type ty in
        let inls1 = mk_inls ty1
        and inls2 = mk_inls ty2 in
        let inl = mk_const("INL",[ty1,aty; ty2,bty])
        and inr = mk_const("INR",[ty1,aty; ty2,bty]) in
        map (curry mk_comb inl) inls1 @ map (curry mk_comb inr) inls2 in
      fun ty -> let bods = mk_inls ty in
                map (fun t -> mk_abs(find_term is_var t,t)) bods in
    let mk_outls =
      let rec mk_inls sof ty =
        if is_vartype ty then [sof] else
        let _,[ty1;ty2] = dest_type ty in
        let outl = mk_const("OUTL",[ty1,aty; ty2,bty])
        and outr = mk_const("OUTR",[ty1,aty; ty2,bty]) in
        mk_inls (mk_comb(outl,sof)) ty1 @ mk_inls (mk_comb(outr,sof)) ty2 in
      fun ty -> let x = mk_var("x",ty) in
                map (curry mk_abs x) (mk_inls x ty) in
    let mk_newfun fn outl =
      let s,ty = dest_var fn in
      let dty = hd(snd(dest_type ty)) in
      let x = mk_var("x",dty) in
      let y,bod = dest_abs outl in
      let r = mk_abs(x,vsubst[mk_comb(fn,x),y] bod) in
      let l = mk_var(s,type_of r) in
      let th1 = ASSUME (mk_eq(l,r)) in
      RIGHT_BETAS [x] th1 in
    fun th ->
      let avs,ebod = strip_forall(concl th) in
      let evs,bod = strip_exists ebod in
      let n = length evs in
      if n = 1 then th else
      let tys = map (fun i -> mk_vartype ("Z"^(string_of_int i)))
                    (0--(n - 1)) in
      let sty = mk_sum tys in
      let inls = mk_inls sty
      and outls = mk_outls sty in
      let zty = type_of(rand(snd(strip_forall(hd(conjuncts bod))))) in
      let ith = INST_TYPE [sty,zty] th in
      let avs,ebod = strip_forall(concl ith) in
      let evs,bod = strip_exists ebod in
      let fns' = map2 mk_newfun evs outls in
      let fnalist = zip evs (map (rator o lhs o concl) fns')
      and inlalist = zip evs inls
      and outlalist = zip evs outls in
      let hack_clause tm =
        let avs,bod = strip_forall tm in
        let l,r = dest_eq bod in
        let fn,args = strip_comb r in
        let pargs = map
          (fun a -> let g = genvar(type_of a) in
                    if is_var a then g,g else
                    let outl = assoc (rator a) outlalist in
                    mk_comb(outl,g),g) args in
        let args',args'' = unzip pargs in
        let inl = assoc (rator l) inlalist in
        let rty = hd(snd(dest_type(type_of inl))) in
        let nty = itlist (mk_fun_ty o type_of) args' rty in
        let fn' = mk_var(fst(dest_var fn),nty) in
        let r' = list_mk_abs(args'',mk_comb(inl,list_mk_comb(fn',args'))) in
        r',fn in
      let defs = map hack_clause (conjuncts bod) in
      let jth = BETA_RULE (SPECL (map fst defs) ith) in
      let bth = ASSUME (snd(strip_exists(concl jth))) in
      let finish_clause th =
        let avs,bod = strip_forall (concl th) in
        let outl = assoc (rator (lhand bod)) outlalist in
        GENL avs (BETA_RULE (AP_TERM outl (SPECL avs th))) in
      let cth = end_itlist CONJ (map finish_clause (CONJUNCTS bth)) in
      let dth = ELIM_OUTCOMBS cth in
      let eth = GEN_REWRITE_RULE ONCE_DEPTH_CONV (map SYM fns') dth in
      let fth = itlist SIMPLE_EXISTS (map snd fnalist) eth in
      let dtms = map (hd o hyp) fns' in
      let gth = itlist (fun e th -> let l,r = dest_eq e in
                        MP (INST [r,l] (DISCH e th)) (REFL r)) dtms fth in
      let hth = PROVE_HYP jth (itlist SIMPLE_CHOOSE evs gth) in
      let xvs = map (fst o strip_comb o rand o snd o strip_forall)
                    (conjuncts(concl eth)) in
      GENL xvs hth in
  fun def -> let ith,rth = define_type_raw def in
             ith,generalize_recursion_theorem rth;;

(* ------------------------------------------------------------------------- *)
(* Set up options and lists.                                                 *)
(* ------------------------------------------------------------------------- *)

let option_INDUCT,option_RECURSION =
  define_type_raw
   (parse_inductive_type_specification "option = NONE | SOME A");;

let list_INDUCT,list_RECURSION =
  define_type_raw
   (parse_inductive_type_specification "list = NIL | CONS A list");;

let FORALL_OPTION_THM = Miz3_inline.prove
 (`!P:A option->bool. (!x. P x) <=> P NONE /\ !a. P(SOME a)`,
  ("@binding:ind_types.ml:889:4:FORALL_OPTION_THM:0", {miz|!(P:(A)option->bool).
    (!(x:(A)option). (P:(A)option->bool) (x:(A)option)) =
    ((P:(A)option->bool) (NONE:(A)option) /\
     (!(a:A). (P:(A)option->bool) ((SOME:A->(A)option) (a:A)))) [1]
proof
  let P be (A)option->bool;
  (!(x:(A)option). (P:(A)option->bool) (x:(A)option))
  ==> (P:(A)option->bool) (NONE:(A)option) /\
      (!(a:A). (P:(A)option->bool) ((SOME:A->(A)option) (a:A))) [2]
    by SIMP_TAC [];
  (P:(A)option->bool) (NONE:(A)option) /\
  (!(a:A). (P:(A)option->bool) ((SOME:A->(A)option) (a:A)))
  ==> (!(x:(A)option). (P:(A)option->bool) (x:(A)option)) [3]
    by REWRITE_TAC [option_INDUCT];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let EXISTS_OPTION_THM = Miz3_inline.prove
 (`!P:A option->bool. (?x. P x) <=> P NONE \/ ?a. P(SOME a)`,
  ("@binding:ind_types.ml:893:4:EXISTS_OPTION_THM:0", {miz|!(P:(A)option->bool).
    (?(x:(A)option). (P:(A)option->bool) (x:(A)option)) =
    ((P:(A)option->bool) (NONE:(A)option) \/
     (?(a:A). (P:(A)option->bool) ((SOME:A->(A)option) (a:A)))) [1]
proof
  let P be (A)option->bool;
  ~(~(P:(A)option->bool) (NONE:(A)option) /\
    (!(a:A). ~(P:(A)option->bool) ((SOME:A->(A)option) (a:A)))) =
  ((P:(A)option->bool) (NONE:(A)option) \/
   ~(!(a:A). ~(P:(A)option->bool) ((SOME:A->(A)option) (a:A)))) [2]
    by MESON_TAC [];
  ~(!(x:(A)option). ~(P:(A)option->bool) (x:(A)option)) =
  ((P:(A)option->bool) (NONE:(A)option) \/
   ~(!(a:A). ~(P:(A)option->bool) ((SOME:A->(A)option) (a:A)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_OPTION_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "(?x. P x) <=> ~(!x. ~P x)")]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tools for proving injectivity and distinctness of constructors.           *)
(* ------------------------------------------------------------------------- *)

let prove_constructors_injective =
  let DEPAIR = GEN_REWRITE_RULE TOP_SWEEP_CONV [PAIR_EQ] in
  let prove_distinctness ax pat =
    let f,args = strip_comb pat in
    let rt = end_itlist (curry mk_pair) args in
    let ty = mk_fun_ty (type_of pat) (type_of rt) in
    let fn = genvar ty in
    let dtm = mk_eq(mk_comb(fn,pat),rt) in
    let eth = prove_recursive_functions_exist ax (list_mk_forall(args,dtm)) in
    let args' = variants args args in
    let atm = mk_eq(pat,list_mk_comb(f,args')) in
    let ath = ASSUME atm in
    let bth = AP_TERM fn ath in
    let cth1 = SPECL args (ASSUME(snd(dest_exists(concl eth)))) in
    let cth2 = INST (zip args' args) cth1 in
    let pth = TRANS (TRANS (SYM cth1) bth) cth2 in
    let qth = DEPAIR pth in
    let qtm = concl qth in
    let rth = rev_itlist (C(curry MK_COMB)) (CONJUNCTS(ASSUME qtm)) (REFL f) in
    let tth = IMP_ANTISYM_RULE (DISCH atm qth) (DISCH qtm rth) in
    let uth = GENL args (GENL args' tth) in
    PROVE_HYP eth (SIMPLE_CHOOSE fn uth) in
  fun ax ->
    let cls = conjuncts(snd(strip_exists(snd(strip_forall(concl ax))))) in
    let pats = map (rand o lhand o snd o strip_forall) cls in
    end_itlist CONJ (mapfilter (prove_distinctness ax) pats);;

let prove_constructors_distinct =
  let num_ty = `:num` in
  let rec allopairs f l m =
    if l = [] then [] else
    map (f (hd l)) (tl m) @ allopairs f (tl l) (tl m) in
  let NEGATE = GEN_ALL o CONV_RULE (REWR_CONV (TAUT `a ==> F <=> ~a`)) in
  let prove_distinct ax pat =
    let nums = map mk_small_numeral (0--(length pat - 1)) in
    let fn = genvar (mk_type("fun",[type_of(hd pat); num_ty])) in
    let ls = map (curry mk_comb fn) pat in
    let defs = map2 (fun l r -> list_mk_forall(frees (rand l),mk_eq(l,r)))
      ls nums in
    let eth = prove_recursive_functions_exist ax (list_mk_conj defs) in
    let ev,bod = dest_exists(concl eth) in
    let REWRITE = GEN_REWRITE_RULE ONCE_DEPTH_CONV (CONJUNCTS (ASSUME bod)) in
    let pat' = map
     (fun t -> let f,args = if is_numeral t then t,[] else strip_comb t in
               list_mk_comb(f,variants args args)) pat in
    let pairs = allopairs (curry mk_eq) pat pat' in
    let nths = map (REWRITE o AP_TERM fn o ASSUME) pairs in
    let fths = map2 (fun t th -> NEGATE (DISCH t (CONV_RULE NUM_EQ_CONV th)))
      pairs nths in
    CONJUNCTS(PROVE_HYP eth (SIMPLE_CHOOSE ev (end_itlist CONJ fths))) in
  fun ax ->
    let cls = conjuncts(snd(strip_exists(snd(strip_forall(concl ax))))) in
    let lefts = map (dest_comb o lhand o snd o strip_forall) cls in
    let fns = itlist (insert o fst) lefts [] in
    let pats = map (fun f -> map snd (filter ((=)f o fst) lefts)) fns in
    end_itlist CONJ
     (end_itlist (@) (mapfilter (prove_distinct ax) pats));;

(* ------------------------------------------------------------------------- *)
(* Automatically prove the case analysis theorems.                           *)
(* ------------------------------------------------------------------------- *)

let prove_cases_thm =
  let mk_exclauses x rpats =
    let xts = map (fun t -> list_mk_exists(frees t,mk_eq(x,t))) rpats in
    mk_abs(x,list_mk_disj xts) in
  let prove_triv tm =
    let evs,bod = strip_exists tm in
    let l,r = dest_eq bod in
    if l = r then REFL l else
    let lf,largs = strip_comb l
    and rf,rargs = strip_comb r in
    if lf = rf then
      let ths = map (ASSUME o mk_eq) (zip rargs largs) in
      let th1 = rev_itlist (C (curry MK_COMB)) ths (REFL lf) in
      itlist EXISTS_EQUATION (map concl ths) (SYM th1)
    else failwith "prove_triv" in
  let rec prove_disj tm =
    if is_disj tm then
      let l,r = dest_disj tm in
      try DISJ1 (prove_triv l) r
      with Failure _ -> DISJ2 l (prove_disj r)
    else
      prove_triv tm in
  let prove_eclause tm =
    let avs,bod = strip_forall tm in
    let ctm = if is_imp bod then rand bod else bod in
    let cth = prove_disj ctm in
    let dth = if is_imp bod then DISCH (lhand bod) cth else cth in
    GENL avs dth in
  fun th ->
    let avs,bod = strip_forall(concl th) in
    let cls = map (snd o strip_forall) (conjuncts(lhand bod)) in
    let pats = map (fun t -> if is_imp t then rand t else t) cls in
    let spats = map dest_comb pats in
    let preds = itlist (insert o fst) spats [] in
    let rpatlist = map
      (fun pr -> map snd (filter (fun (p,x) -> p = pr) spats)) preds in
    let xs = make_args "x" (freesl pats) (map (type_of o hd) rpatlist) in
    let xpreds = map2 mk_exclauses xs rpatlist in
    let ith = BETA_RULE (INST (zip xpreds preds) (SPEC_ALL th)) in
    let eclauses = conjuncts(fst(dest_imp(concl ith))) in
    MP ith (end_itlist CONJ (map prove_eclause eclauses));;

(* ------------------------------------------------------------------------- *)
(* Now deal with nested recursion. Need a store of previous theorems.        *)
(* ------------------------------------------------------------------------- *)

inductive_type_store :=
 ["list",(2,list_INDUCT,list_RECURSION);
  "option",(2,option_INDUCT,option_RECURSION);
  "sum",(2,sum_INDUCT,sum_RECURSION)] @
 (!inductive_type_store);;

(* ------------------------------------------------------------------------- *)
(* Also add a cached rewrite of distinctness and injectivity theorems. Since *)
(* there can be quadratically many distinctness clauses, it would really be  *)
(* preferable to have a conversion, but this seems OK up 100 constructors.   *)
(* ------------------------------------------------------------------------- *)

let basic_rectype_net = ref empty_net;;
let distinctness_store = ref ["bool",TAUT `(T <=> F) <=> F`];;
let injectivity_store = ref [];;

let extend_rectype_net (tyname,(_,_,rth)) =
  let ths1 = try [prove_constructors_distinct rth] with Failure _ -> []
  and ths2 = try [prove_constructors_injective rth] with Failure _ -> [] in
  let canon_thl = itlist (mk_rewrites false) (ths1 @ ths2) [] in
  distinctness_store := map (fun th -> tyname,th) ths1 @ (!distinctness_store);
  injectivity_store := map (fun th -> tyname,th) ths2 @ (!injectivity_store);
  basic_rectype_net :=
    itlist (net_of_thm true) canon_thl (!basic_rectype_net);;

do_list extend_rectype_net (!inductive_type_store);;

(* ------------------------------------------------------------------------- *)
(* Return distinctness and injectivity for a type by simple lookup.          *)
(* ------------------------------------------------------------------------- *)

let distinctness ty = assoc ty (!distinctness_store);;

let injectivity ty = assoc ty (!injectivity_store);;

let cases ty =
  if ty = "num" then num_CASES else
  let _,ith,_ = assoc ty (!inductive_type_store) in prove_cases_thm ith;;

let option_DISTINCT = Miz3_inline.prove
 (`!a:A. ~(SOME a = NONE)`,
  ("@binding:ind_types.ml:1049:4:option_DISTINCT:0", {miz|!(a:A). ~((SOME:A->(A)option) (a:A) = (NONE:(A)option)) [1] by REWRITE_TAC [distinctness "option"];
|miz}));;

let option_INJ = Miz3_inline.prove
 (`!a b:A. SOME a = SOME b <=> a = b`,
  ("@binding:ind_types.ml:1053:4:option_INJ:0", {miz|!(a:A) (b:A).
    ((SOME:A->(A)option) (a:A) = (SOME:A->(A)option) (b:A)) =
    (a:A) =
    (b:A) [1] by REWRITE_TAC [injectivity "option"];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Convenient definitions for type isomorphism.                              *)
(* ------------------------------------------------------------------------- *)

let ISO = new_definition
  `ISO (f:A->B) (g:B->A) <=> (!x. f(g x) = x) /\ (!y. g(f y) = y)`;;

let ISO_REFL = Miz3_inline.prove
 (`ISO (\x:A. x) (\x. x)`,
  ("@binding:ind_types.ml:1064:4:ISO_REFL:0", {miz|(ISO:(A->A)->(A->A)->bool) (\(x:A). (x:A)) (\(x:A). (x:A)) [1] by REWRITE_TAC [ISO];
|miz}));;

let ISO_FUN = Miz3_inline.prove
 (`ISO (f:A->A') f' /\ ISO (g:B->B') g'
   ==> ISO (\h a'. g(h(f' a'))) (\h a. g'(h(f a)))`,
  ("@binding:ind_types.ml:1068:4:ISO_FUN:0", {miz|parameter g be B->B';
parameter f' be A'->A;
parameter g' be B'->B;
parameter f be A->A';
(ISO:(A->A')->(A'->A)->bool) (f:A->A') (f':A'->A) /\
(ISO:(B->B')->(B'->B)->bool) (g:B->B') (g':B'->B)
==> (ISO:((A->B)->A'->B')->((A'->B')->A->B)->bool)
    (\(h:A->B) (a':A'). (g:B->B') ((h:A->B) ((f':A'->A) (a':A'))))
    (\(h:A'->B') (a:A). (g':B'->B) ((h:A'->B') ((f:A->A') (a:A)))) [1]
proof
  ((!(x:A'). (f:A->A') ((f':A'->A) (x:A')) = (x:A')) /\
   (!(y:A). (f':A'->A) ((f:A->A') (y:A)) = (y:A))) /\
  (!(x:B'). (g:B->B') ((g':B'->B) (x:B')) = (x:B')) /\
  (!(y:B). (g':B'->B) ((g:B->B') (y:B)) = (y:B))
  ==> (!(x:A'->B') (x':A').
           (g:B->B')
           ((g':B'->B) ((x:A'->B') ((f:A->A') ((f':A'->A) (x':A'))))) =
           (x:A'->B') (x':A')) /\
      (!(y:A->B) (x:A).
           (g':B'->B)
           ((g:B->B') ((y:A->B) ((f':A'->A) ((f:A->A') (x:A))))) =
           (y:A->B) (x:A)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ISO; FUN_EQ_THM]),2;
|miz}));;

let ISO_USAGE = Miz3_inline.prove
 (`ISO f g
   ==> (!P. (!x. P x) <=> (!x. P(g x))) /\
       (!P. (?x. P x) <=> (?x. P(g x))) /\
       (!(a:A) (b:B). (a = g b) <=> (f a = b))`,
  ("@binding:ind_types.ml:1073:4:ISO_USAGE:0", {miz|parameter g be B->A;
parameter f be A->B;
(ISO:(A->B)->(B->A)->bool) (f:A->B) (g:B->A)
==> (!(P:A->bool).
         (!(x:A). (P:A->bool) (x:A)) =
         (!(x:B). (P:A->bool) ((g:B->A) (x:B)))) /\
    (!(P:A->bool).
         (?(x:A). (P:A->bool) (x:A)) =
         (?(x:B). (P:A->bool) ((g:B->A) (x:B)))) /\
    (!(a:A) (b:B). ((a:A) = (g:B->A) (b:B)) = (f:A->B) (a:A) = (b:B)) [1]
proof
  (!(x:B). (f:A->B) ((g:B->A) (x:B)) = (x:B)) /\
  (!(y:A). (g:B->A) ((f:A->B) (y:A)) = (y:A))
  ==> (!(P:A->bool).
           (!(x:A). (P:A->bool) (x:A)) =
           (!(x:B). (P:A->bool) ((g:B->A) (x:B)))) /\
      (!(P:A->bool).
           (?(x:A). (P:A->bool) (x:A)) =
           (?(x:B). (P:A->bool) ((g:B->A) (x:B)))) /\
      (!(a:A) (b:B). ((a:A) = (g:B->A) (b:B)) = (f:A->B) (a:A) = (b:B)) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ISO; FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence extend type definition to nested types.                             *)
(* ------------------------------------------------------------------------- *)

let define_type_raw =

  (* ----------------------------------------------------------------------- *)
  (* Dispose of trivial antecedent.                                          *)
  (* ----------------------------------------------------------------------- *)

  let TRIV_ANTE_RULE =
    let TRIV_IMP_CONV tm =
      let avs,bod = strip_forall tm in
      let bth =
        if is_eq bod then REFL (rand bod) else
        let ant,con = dest_imp bod in
        let ith = SUBS_CONV (CONJUNCTS(ASSUME ant)) (lhs con) in
        DISCH ant ith in
      GENL avs bth in
    fun th ->
      let tm = concl th in
      if is_imp tm then
        let ant,con = dest_imp(concl th) in
        let cjs = conjuncts ant in
        let cths = map TRIV_IMP_CONV cjs in
        MP th (end_itlist CONJ cths)
      else th in

  (* ----------------------------------------------------------------------- *)
  (* Lift type bijections to "arbitrary" (well, free rec or function) type.  *)
  (* ----------------------------------------------------------------------- *)

  let ISO_EXPAND_CONV = PURE_ONCE_REWRITE_CONV[ISO] in

  let rec lift_type_bijections iths cty =
    let itys = map (hd o snd o dest_type o type_of o lhand o concl) iths in
    try assoc cty (zip itys iths) with Failure _ ->
    if not (exists (C occurs_in cty) itys)
    then INST_TYPE [cty,aty] ISO_REFL else
    let tycon,isotys = dest_type cty in
    if tycon = "fun"
    then MATCH_MP ISO_FUN
           (end_itlist CONJ (map (lift_type_bijections iths) isotys))
    else failwith
            ("lift_type_bijections: Unexpected type operator \""^tycon^"\"") in

  (* ----------------------------------------------------------------------- *)
  (* Prove isomorphism of nested types where former is the smaller.          *)
  (* ----------------------------------------------------------------------- *)

  let DE_EXISTENTIALIZE_RULE =
    let pth = Miz3_inline.prove
     (`(?) P ==> (c = (@)P) ==> P c`,
      ("@binding:ind_types.ml:1131:14:__miz3_local_52724:0", {miz|parameter P be ?33583->bool;
parameter c be ?33583;
((?):(?33583->bool)->bool) (P:?33583->bool)
==> (c:?33583) = ((@):(?33583->bool)->?33583) (P:?33583->bool)
==> (P:?33583->bool) (c:?33583) [1]
proof
  (?(x:?33583). (P:?33583->bool) (x:?33583))
  ==> (c:?33583) = ((@):(?33583->bool)->?33583) (P:?33583->bool)
  ==> (P:?33583->bool) (c:?33583) [2]
  proof
    assume ?(x:?33583). (P:?33583->bool) (x:?33583) [3];
    (P:?33583->bool) (((@):(?33583->bool)->?33583) (P:?33583->bool)) [4]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SELECT_AX),3,3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX]),2;
|miz})) in
    let USE_PTH = MATCH_MP pth in
    let rec DE_EXISTENTIALIZE_RULE th =
      if not (is_exists(concl th)) then [],th else
      let th1 = USE_PTH th in
      let v1 = rand(rand(concl th1)) in
      let gv = genvar(type_of v1) in
      let th2 = CONV_RULE BETA_CONV (UNDISCH (INST [gv,v1] th1)) in
      let vs,th3 = DE_EXISTENTIALIZE_RULE th2 in
      gv::vs,th3 in
    DE_EXISTENTIALIZE_RULE in

  let grab_type = type_of o rand o lhand o snd o strip_forall in

  let clause_corresponds cl0  =
    let f0,ctm0 = dest_comb (lhs cl0) in
    let c0 = fst(dest_const(fst(strip_comb ctm0))) in
    let dty0,rty0 = dest_fun_ty (type_of f0) in
    fun cl1 ->
      let f1,ctm1 = dest_comb (lhs cl1) in
      let c1 = fst(dest_const(fst(strip_comb ctm1))) in
      let dty1,rty1 = dest_fun_ty (type_of f1) in
      c0 = c1 && dty0 = rty1 && rty0 = dty1 in

  let prove_inductive_types_isomorphic n k (ith0,rth0) (ith1,rth1) =
    let sth0 = SPEC_ALL rth0
    and sth1 = SPEC_ALL rth1
    and t_tm = concl TRUTH in
    let pevs0,pbod0 = strip_exists (concl sth0)
    and pevs1,pbod1 = strip_exists (concl sth1) in
    let pcjs0,qcjs0 = chop_list k (conjuncts pbod0)
    and pcjs1,qcjs1 = chop_list k (snd(chop_list n (conjuncts pbod1))) in
    let tyal0 = setify (zip (map grab_type pcjs1) (map grab_type pcjs0)) in
    let tyal1 = map (fun (a,b) -> (b,a)) tyal0 in
    let tyins0 = map
     (fun f -> let domty,ranty = dest_fun_ty (type_of f) in
               tysubst tyal0 domty,ranty) pevs0
    and tyins1 = map
     (fun f -> let domty,ranty = dest_fun_ty (type_of f) in
               tysubst tyal1 domty,ranty) pevs1 in
    let tth0 = INST_TYPE tyins0 sth0
    and tth1 = INST_TYPE tyins1 sth1 in
    let evs0,bod0 = strip_exists(concl tth0)
    and evs1,bod1 = strip_exists(concl tth1) in
    let lcjs0,rcjs0 = chop_list k (map (snd o strip_forall) (conjuncts bod0))
    and lcjs1,rcjsx = chop_list k (map (snd o strip_forall)
      (snd(chop_list n (conjuncts bod1)))) in
    let rcjs1 =  map (fun t -> find (clause_corresponds t) rcjsx) rcjs0 in
    let proc_clause tm0 tm1 =
      let l0,r0 = dest_eq tm0
      and l1,r1 = dest_eq tm1 in
      let vc0,wargs0 = strip_comb r0 in
      let con0,vargs0 = strip_comb(rand l0) in
      let gargs0 = map (genvar o type_of) wargs0 in
      let nestf0 = map (fun a -> can (find (fun t -> is_comb t && rand t = a))
        wargs0) vargs0 in
      let targs0 = map2 (fun a f ->
        if f then find (fun t -> is_comb t && rand t = a) wargs0 else a)
         vargs0 nestf0 in
      let gvlist0 = zip wargs0 gargs0 in
      let xargs = map (fun v -> assoc v gvlist0) targs0 in
      let inst0 =
        list_mk_abs(gargs0,list_mk_comb(fst(strip_comb(rand l1)),xargs)),vc0 in
      let vc1,wargs1 = strip_comb r1 in
      let con1,vargs1 = strip_comb(rand l1) in
      let gargs1 = map (genvar o type_of) wargs1 in
      let targs1 = map2
        (fun a f -> if f then
                    find (fun t -> is_comb t && rand t = a) wargs1
                    else a) vargs1 nestf0 in
      let gvlist1 = zip wargs1 gargs1 in
      let xargs = map (fun v -> assoc v gvlist1) targs1 in
      let inst1 =
        list_mk_abs(gargs1,list_mk_comb(fst(strip_comb(rand l0)),xargs)),vc1 in
      inst0,inst1 in
    let insts0,insts1 = unzip (map2 proc_clause (lcjs0@rcjs0) (lcjs1@rcjs1)) in
    let uth0 = BETA_RULE(INST insts0 tth0)
    and uth1 = BETA_RULE(INST insts1 tth1) in
    let efvs0,sth0 = DE_EXISTENTIALIZE_RULE uth0
    and efvs1,sth1 = DE_EXISTENTIALIZE_RULE uth1 in
    let efvs2 = map
     (fun t1 -> find (fun t2 -> hd(tl(snd(dest_type(type_of t1)))) =
                                hd(snd(dest_type(type_of t2)))) efvs1) efvs0 in
    let isotms = map2 (fun ff gg -> list_mk_icomb "ISO" [ff;gg]) efvs0 efvs2 in
    let ctm = list_mk_conj isotms in
    let cth1 = ISO_EXPAND_CONV ctm in
    let ctm1 = rand(concl cth1) in
    let cjs = conjuncts ctm1 in
    let eee = map (fun n -> n mod 2 = 0) (0--(length cjs - 1)) in
    let cjs1,cjs2 = partition fst (zip eee cjs) in
    let ctm2 = mk_conj(list_mk_conj (map snd cjs1),
                       list_mk_conj (map snd cjs2)) in
    let DETRIV_RULE = TRIV_ANTE_RULE o REWRITE_RULE[sth0;sth1] in
    let jth0 =
      let itha = SPEC_ALL ith0 in
      let icjs = conjuncts(rand(concl itha)) in
      let cinsts = map
        (fun tm -> tryfind (fun vtm -> term_match [] vtm tm) icjs)
        (conjuncts (rand ctm2)) in
      let tvs = subtract (fst(strip_forall(concl ith0)))
                  (itlist (fun (_,x,_) -> union (map snd x)) cinsts []) in
      let ctvs =
        map (fun p -> let x = mk_var("x",hd(snd(dest_type(type_of p)))) in
                             mk_abs(x,t_tm),p) tvs in
      DETRIV_RULE (INST ctvs (itlist INSTANTIATE cinsts itha))
    and jth1 =
      let itha = SPEC_ALL ith1 in
      let icjs = conjuncts(rand(concl itha)) in
      let cinsts = map
        (fun tm -> tryfind (fun vtm -> term_match [] vtm tm) icjs)
        (conjuncts (lhand ctm2)) in
      let tvs = subtract (fst(strip_forall(concl ith1)))
                    (itlist (fun (_,x,_) -> union (map snd x)) cinsts []) in
      let ctvs =
        map (fun p -> let x = mk_var("x",hd(snd(dest_type(type_of p)))) in
                               mk_abs(x,t_tm),p) tvs in
      DETRIV_RULE (INST ctvs (itlist INSTANTIATE cinsts itha)) in
    let cths4 = map2 CONJ (CONJUNCTS jth0) (CONJUNCTS jth1) in
    let cths5 = map (PURE_ONCE_REWRITE_RULE[GSYM ISO]) cths4 in
    let cth6 = end_itlist CONJ cths5 in
    cth6,CONJ sth0 sth1 in

  (* ----------------------------------------------------------------------- *)
  (* Define nested type by doing a 1-level unwinding.                        *)
  (* ----------------------------------------------------------------------- *)

  let SCRUB_ASSUMPTION th =
    let hyps = hyp th in
    let eqn = find (fun t -> let x = lhs t in
                             forall (fun u -> not (free_in x (rand u))) hyps)
                   hyps in
    let l,r = dest_eq eqn in
    MP (INST [r,l] (DISCH eqn th)) (REFL r) in

  let define_type_basecase def =
    let add_id s = fst(dest_var(genvar bool_ty)) in
    let def' = map (I F_F (map (add_id F_F I))) def in
    define_type_raw def' in

  let SIMPLE_BETA_RULE = GSYM o PURE_REWRITE_RULE[BETA_THM; FUN_EQ_THM] in
  let ISO_USAGE_RULE = MATCH_MP ISO_USAGE in
  let SIMPLE_ISO_EXPAND_RULE = CONV_RULE(REWR_CONV ISO) in

  let REWRITE_FUN_EQ_RULE =
    let ths = itlist (mk_rewrites false) [FUN_EQ_THM] [] in
    let net = itlist (net_of_thm false) ths (basic_net()) in
    CONV_RULE o GENERAL_REWRITE_CONV true TOP_DEPTH_CONV net in

  let is_nested vs ty =
    not (is_vartype ty) && not (intersect (tyvars ty) vs = []) in
  let rec modify_type alist ty =
    try rev_assoc ty alist
    with Failure _ -> try
        let tycon,tyargs = dest_type ty in
        mk_type(tycon,map (modify_type alist) tyargs)
    with Failure _ -> ty in
  let modify_item alist (s,l) =
    s,map (modify_type alist) l in
  let modify_clause alist (l,lis) =
     l,map (modify_item alist) lis in
  let recover_clause id tm =
    let con,args = strip_comb tm in
    fst(dest_const con)^id,map type_of args in
  let rec create_auxiliary_clauses nty =
    let id = fst(dest_var(genvar bool_ty)) in
    let tycon,tyargs = dest_type nty in
    let k,ith,rth = try assoc tycon (!inductive_type_store) with Failure _ ->
      failwith ("Can't find definition for nested type: "^tycon) in
    let evs,bod = strip_exists(snd(strip_forall(concl rth))) in
    let cjs = map (lhand o snd o strip_forall) (conjuncts bod) in
    let rtys = map (hd o snd o dest_type o type_of) evs in
    let tyins = tryfind (fun vty -> type_match vty nty []) rtys in
    let cjs' = map (inst tyins o rand) (fst(chop_list k cjs)) in
    let mtys = itlist (insert o type_of) cjs' [] in
    let pcons = map (fun ty -> filter (fun t -> type_of t = ty) cjs') mtys in
    let cls' = zip mtys (map (map (recover_clause id)) pcons) in
    let tyal = map (fun ty -> mk_vartype(fst(dest_type ty)^id),ty) mtys in
    let cls'' = map (modify_type tyal F_F map (modify_item tyal)) cls' in
    k,tyal,cls'',INST_TYPE tyins ith,INST_TYPE tyins rth in
  let rec define_type_nested def =
    let n = length(itlist (@) (map (map fst o snd) def) []) in
    let newtys = map fst def in
    let utys = unions (itlist (union o map snd o snd) def []) in
    let rectys = filter (is_nested newtys) utys in
    if rectys = [] then
      let th1,th2 = define_type_basecase def in n,th1,th2 else
    let nty = hd (sort (fun t1 t2 -> occurs_in t2 t1) rectys) in
    let k,tyal,ncls,ith,rth = create_auxiliary_clauses nty in
    let cls = map (modify_clause tyal) def @ ncls in
    let _,ith1,rth1 = define_type_nested cls in
    let xnewtys = map (hd o snd o dest_type o type_of)
                      (fst(strip_exists(snd(strip_forall(concl rth1))))) in
    let xtyal = map (fun ty -> let s = dest_vartype ty in
                               find (fun t -> fst(dest_type t) = s) xnewtys,ty)
                    (map fst cls) in
    let ith0 = INST_TYPE xtyal ith
    and rth0 = INST_TYPE xtyal rth in
    let isoth,rclauses =
      prove_inductive_types_isomorphic n k (ith0,rth0) (ith1,rth1) in
    let irth3 = CONJ ith1 rth1 in
    let vtylist = itlist (insert o type_of) (variables(concl irth3)) [] in
    let isoths = CONJUNCTS isoth in
    let isotys = map (hd o snd o dest_type o type_of o lhand o concl) isoths in
    let ctylist = filter
      (fun ty -> exists (fun t -> occurs_in t ty) isotys) vtylist in
    let atylist = itlist
      (union o striplist dest_fun_ty) ctylist [] in
    let isoths' = map (lift_type_bijections isoths)
      (filter (fun ty -> exists (fun t -> occurs_in t ty) isotys) atylist) in
    let cisoths = map (BETA_RULE o lift_type_bijections isoths')
      ctylist in
    let uisoths = map ISO_USAGE_RULE cisoths in
    let visoths = map (ASSUME o concl) uisoths in
    let irth4 = itlist PROVE_HYP uisoths (REWRITE_FUN_EQ_RULE visoths irth3) in
    let irth5 = REWRITE_RULE
      (rclauses :: map SIMPLE_ISO_EXPAND_RULE isoths') irth4 in
    let irth6 = repeat SCRUB_ASSUMPTION irth5 in
    let ncjs = filter (fun t -> exists (fun v -> not(is_var v))
                             (snd(strip_comb(rand(lhs(snd(strip_forall t)))))))
                      (conjuncts(snd(strip_exists
                         (snd(strip_forall(rand(concl irth6))))))) in
    let mk_newcon tm =
      let vs,bod = strip_forall tm in
      let rdeb = rand(lhs bod) in
      let rdef = list_mk_abs(vs,rdeb) in
      let newname = fst(dest_var(genvar bool_ty)) in
      let def = mk_eq(mk_var(newname,type_of rdef),rdef) in
      let dth = new_definition def in
      SIMPLE_BETA_RULE dth in
    let dths = map mk_newcon ncjs in
    let ith6,rth6 = CONJ_PAIR(PURE_REWRITE_RULE dths irth6) in
    n,ith6,rth6 in
  fun def ->
    let newtys = map fst def in
    let truecons = itlist (@) (map (map fst o snd) def) [] in
    let (p,ith0,rth0) = define_type_nested def in
    let avs,etm = strip_forall(concl rth0) in
    let allcls = conjuncts(snd(strip_exists etm)) in
    let relcls = fst(chop_list (length truecons) allcls) in
    let gencons =
      map (repeat rator o rand o lhand o snd o strip_forall) relcls in
    let cdefs =
      map2 (fun s r -> SYM(new_definition (mk_eq(mk_var(s,type_of r),r))))
           truecons gencons in
    let tavs = make_args "f" [] (map type_of avs) in
    let ith1 = SUBS cdefs ith0
    and rth1 = GENL tavs (SUBS cdefs (SPECL tavs rth0)) in
    let retval = p,ith1,rth1 in
    let newentries = map (fun s -> dest_vartype s,retval) newtys in
    (inductive_type_store := newentries @ (!inductive_type_store);
     do_list extend_rectype_net newentries; ith1,rth1);;

(* ----------------------------------------------------------------------- *)
(* The overall function, with rather crude string-based benignity.         *)
(* ----------------------------------------------------------------------- *)

let the_inductive_types = ref
 ["list = NIL | CONS A list",(list_INDUCT,list_RECURSION);
  "option = NONE | SOME A",(option_INDUCT,option_RECURSION);
  "sum = INL A | INR B",(sum_INDUCT,sum_RECURSION)];;

let define_type s =
  try let retval = assoc s (!the_inductive_types) in
      (warn true "Benign redefinition of inductive type"; retval)
  with Failure _ ->
      let defspec = parse_inductive_type_specification s in
      let newtypes = map fst defspec
      and constructors = itlist ((@) o map fst) (map snd defspec) [] in
      if not(length(setify newtypes) = length newtypes)
      then failwith "define_type: multiple definitions of a type"
      else if not(length(setify constructors) = length constructors)
      then failwith "define_type: multiple instances of a constructor"
      else if exists (can get_type_arity o dest_vartype) newtypes
      then let t = find (can get_type_arity) (map dest_vartype newtypes) in
           failwith("define_type: type :"^t^" already defined")
      else if exists (can get_const_type) constructors
      then let t = find (can get_const_type) constructors in
           failwith("define_type: constant "^t^" already defined")
      else
        let retval = define_type_raw defspec in
        the_inductive_types := (s,retval)::(!the_inductive_types); retval;;

(* ------------------------------------------------------------------------- *)
(* Unwinding, and application of patterns. Add easy cases to default net.    *)
(* ------------------------------------------------------------------------- *)

let UNWIND_CONV,MATCH_CONV =
  let pth_0 = prove
   (`(if ?!x. x = a /\ p then @x. x = a /\ p else @x. F) =
     (if p then a else @x. F)`,
    BOOL_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[COND_ID] THEN
    MESON_TAC[])
  and pth_1 = prove
   (`_MATCH x (_SEQPATTERN r s) =
     (if ?y. r x y then _MATCH x r else _MATCH x s) /\
    _FUNCTION (_SEQPATTERN r s) x =
     (if ?y. r x y then _FUNCTION r x else _FUNCTION s x)`,
    REWRITE_TAC[_MATCH; _SEQPATTERN; _FUNCTION] THEN
    MESON_TAC[])
  and pth_2 = prove
   (`((?y. _UNGUARDED_PATTERN (GEQ s t) (GEQ u y)) <=> s = t) /\
     ((?y. _GUARDED_PATTERN (GEQ s t) p (GEQ u y)) <=> s = t /\ p)`,
    REWRITE_TAC[_UNGUARDED_PATTERN; _GUARDED_PATTERN; GEQ_DEF] THEN
    MESON_TAC[])
  and pth_3 = prove
   (`(_MATCH x (\y z. P y z) = if ?!z. P x z then @z. P x z else @x. F) /\
     (_FUNCTION (\y z. P y z) x = if ?!z. P x z then @z. P x z else @x. F)`,
    REWRITE_TAC[_MATCH; _FUNCTION])
  and pth_4 = prove
   (`(_UNGUARDED_PATTERN (GEQ s t) (GEQ u y) <=> y = u /\ s = t) /\
     (_GUARDED_PATTERN (GEQ s t) p (GEQ u y) <=> y = u /\ s = t /\ p)`,
    REWRITE_TAC[_UNGUARDED_PATTERN; _GUARDED_PATTERN; GEQ_DEF] THEN
    MESON_TAC[])
  and pth_5 = prove
   (`(if ?!z. z = k then @z. z = k else @x. F) = k`,
    MESON_TAC[]) in
  let rec INSIDE_EXISTS_CONV conv tm =
    if is_exists tm then BINDER_CONV (INSIDE_EXISTS_CONV conv) tm
    else conv tm in
  let PUSH_EXISTS_CONV =
    let econv = REWR_CONV SWAP_EXISTS_THM in
    let rec conv bc tm =
      try (econv THENC BINDER_CONV(conv bc)) tm
      with Failure _ -> bc tm in
    conv in
  let BREAK_CONS_CONV =
    let conv2 = GEN_REWRITE_CONV DEPTH_CONV [AND_CLAUSES; OR_CLAUSES] THENC
                ASSOC_CONV CONJ_ASSOC in
    fun tm ->
      let conv0 = TOP_SWEEP_CONV(REWRITES_CONV(!basic_rectype_net)) in
      let conv1 = if is_conj tm then LAND_CONV conv0 else conv0 in
      (conv1 THENC conv2) tm in
  let UNWIND_CONV =
    let baseconv = GEN_REWRITE_CONV I
      [UNWIND_THM1; UNWIND_THM2;
       EQT_INTRO(SPEC_ALL EXISTS_REFL);
       EQT_INTRO(GSYM(SPEC_ALL EXISTS_REFL))] in
    let rec UNWIND_CONV tm =
      let evs,bod = strip_exists tm in
      let eqs = conjuncts bod in
      try let eq = find
           (fun tm -> is_eq tm &&
                      let l,r = dest_eq tm in
                      (mem l evs && not (free_in l r)) ||
                      (mem r evs && not (free_in r l))) eqs in
          let l,r = dest_eq eq in
          let v = if mem l evs && not (free_in l r) then l else r in
          let cjs' = eq::(subtract eqs [eq]) in
          let n = length evs - (1 + index v (rev evs)) in
          let th1 = CONJ_ACI_RULE(mk_eq(bod,list_mk_conj cjs')) in
          let th2 = itlist MK_EXISTS evs th1 in
          let th3 = funpow n BINDER_CONV (PUSH_EXISTS_CONV baseconv)
                      (rand(concl th2)) in
          CONV_RULE (RAND_CONV UNWIND_CONV) (TRANS th2 th3)
       with Failure _ -> REFL tm in
     UNWIND_CONV in
  let MATCH_SEQPATTERN_CONV =
    GEN_REWRITE_CONV I [pth_1] THENC
    RATOR_CONV(LAND_CONV
     (BINDER_CONV(RATOR_CONV BETA_CONV THENC BETA_CONV) THENC
      PUSH_EXISTS_CONV(GEN_REWRITE_CONV I [pth_2] THENC BREAK_CONS_CONV) THENC
      UNWIND_CONV THENC
      GEN_REWRITE_CONV DEPTH_CONV
       [EQT_INTRO(SPEC_ALL EQ_REFL); AND_CLAUSES] THENC
      GEN_REWRITE_CONV DEPTH_CONV [EXISTS_SIMP]))
  and MATCH_ONEPATTERN_CONV tm =
    let th1 = GEN_REWRITE_CONV I [pth_3] tm in
    let tm' = body(rand(lhand(rand(concl th1)))) in
    let th2 = (INSIDE_EXISTS_CONV
                (GEN_REWRITE_CONV I [pth_4] THENC
                 RAND_CONV BREAK_CONS_CONV) THENC
               UNWIND_CONV THENC
               GEN_REWRITE_CONV DEPTH_CONV
                [EQT_INTRO(SPEC_ALL EQ_REFL); AND_CLAUSES] THENC
               GEN_REWRITE_CONV DEPTH_CONV [EXISTS_SIMP])
              tm' in
    let conv tm = if tm = lhand(concl th2) then th2 else fail() in
    CONV_RULE
        (RAND_CONV (RATOR_CONV
          (COMB2_CONV (RAND_CONV (BINDER_CONV conv)) (BINDER_CONV conv))))
        th1 in
  let MATCH_SEQPATTERN_CONV_TRIV =
    MATCH_SEQPATTERN_CONV THENC
    GEN_REWRITE_CONV I [COND_CLAUSES]
  and MATCH_SEQPATTERN_CONV_GEN =
    MATCH_SEQPATTERN_CONV THENC
    GEN_REWRITE_CONV TRY_CONV [COND_CLAUSES]
  and MATCH_ONEPATTERN_CONV_TRIV =
    MATCH_ONEPATTERN_CONV THENC
    GEN_REWRITE_CONV I [pth_5]
  and MATCH_ONEPATTERN_CONV_GEN =
    MATCH_ONEPATTERN_CONV THENC
    GEN_REWRITE_CONV TRY_CONV [pth_0; pth_5] in
  do_list extend_basic_convs
   ["MATCH_SEQPATTERN_CONV",
    (`_MATCH x (_SEQPATTERN r s)`,MATCH_SEQPATTERN_CONV_TRIV);
    "FUN_SEQPATTERN_CONV",
    (`_FUNCTION (_SEQPATTERN r s) x`,MATCH_SEQPATTERN_CONV_TRIV);
    "MATCH_ONEPATTERN_CONV",
    (`_MATCH x (\y z. P y z)`,MATCH_ONEPATTERN_CONV_TRIV);
    "FUN_ONEPATTERN_CONV",
    (`_FUNCTION (\y z. P y z) x`,MATCH_ONEPATTERN_CONV_TRIV)];
  (CHANGED_CONV UNWIND_CONV,
   (MATCH_SEQPATTERN_CONV_GEN ORELSEC MATCH_ONEPATTERN_CONV_GEN));;

let FORALL_UNWIND_CONV =
  let PUSH_FORALL_CONV =
     let econv = REWR_CONV SWAP_FORALL_THM in
     let rec conv bc tm =
       try (econv THENC BINDER_CONV(conv bc)) tm
       with Failure _ -> bc tm in
     conv in
  let baseconv = GEN_REWRITE_CONV I
   [MESON[] `(!x. x = a /\ p x ==> q x) <=> (p a ==> q a)`;
    MESON[] `(!x. a = x /\ p x ==> q x) <=> (p a ==> q a)`;
    MESON[] `(!x. x = a ==> q x) <=> q a`;
    MESON[] `(!x. a = x ==> q x) <=> q a`] in
  let rec FORALL_UNWIND_CONV tm =
    try let avs,bod = strip_forall tm in
        let ant,con = dest_imp bod in
        let eqs = conjuncts ant in
        let eq = find (fun tm ->
          is_eq tm &&
          let l,r = dest_eq tm in
          (mem l avs && not (free_in l r)) ||
          (mem r avs && not (free_in r l))) eqs in
        let l,r = dest_eq eq in
        let v = if mem l avs && not (free_in l r) then l else r in
        let cjs' = eq::(subtract eqs [eq]) in
        let n = length avs - (1 + index v (rev avs)) in
        let th1 = CONJ_ACI_RULE(mk_eq(ant,list_mk_conj cjs')) in
        let th2 = AP_THM (AP_TERM (rator(rator bod)) th1) con in
        let th3 = itlist MK_FORALL avs th2 in
        let th4 = funpow n BINDER_CONV (PUSH_FORALL_CONV baseconv)
                    (rand(concl th3)) in
        CONV_RULE (RAND_CONV FORALL_UNWIND_CONV) (TRANS th3 th4)
    with Failure _ -> REFL tm in
  FORALL_UNWIND_CONV;;

(* ========================================================================= *)
(* Binomial coefficients and the binomial theorem.                           *)
(* ========================================================================= *)

let binom = define
  `(!n. binom(n,0) = 1) /\
   (!k. binom(0,SUC(k)) = 0) /\
   (!n k. binom(SUC(n),SUC(k)) = binom(n,SUC(k)) + binom(n,k))`;;

let BINOM_0 = Miz3_inline.prove
 (`!n. binom(0,n) = if n = 0 then 1 else 0`,
  ("@binding:Library/binomial.ml:10:4:BINOM_0:0", {miz|!(n:num).
    (binom:num#num->num) (0,(n:num)) = (if (n:num) = 0 then 1 else 0) [1]
proof
  (binom:num#num->num) (0,0) = (if 0 = 0 then 1 else 0) [2]
    by REWRITE_TAC [binom; NOT_SUC];
  !(n:num).
      (binom:num#num->num) (0,(n:num)) = (if (n:num) = 0 then 1 else 0)
      ==> (binom:num#num->num) (0,(SUC:num->num) (n:num)) =
          (if (SUC:num->num) (n:num) = 0 then 1 else 0) [3]
  proof
    let n be num;
    assume (binom:num#num->num) (0,(n:num)) =
           (if (n:num) = 0 then 1 else 0) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [binom; NOT_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINOM_LT = Miz3_inline.prove
 (`!n k. n < k ==> binom(n,k) = 0`,
  ("@binding:Library/binomial.ml:14:4:BINOM_LT:0", {miz|!(n:num) (k:num).
    (n:num) < (k:num) ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [1]
proof
  0 < 0 ==> (binom:num#num->num) (0,0) = 0 [2]
    by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
  !(k:num).
      (0 < (k:num) ==> (binom:num#num->num) (0,(k:num)) = 0)
      ==> 0 < (SUC:num->num) (k:num)
      ==> (binom:num#num->num) (0,(SUC:num->num) (k:num)) = 0 [3]
  proof
    let k be num;
    assume 0 < (k:num) ==> (binom:num#num->num) (0,(k:num)) = 0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [binom; ARITH; LT_SUC; LT]),4;
  !(k:num). 0 < (k:num) ==> (binom:num#num->num) (0,(k:num)) = 0 [5]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  !(n:num).
      (!(k:num).
           (n:num) < (k:num)
           ==> (binom:num#num->num) ((n:num),(k:num)) = 0)
      ==> (!(k:num).
               (SUC:num->num) (n:num) < (k:num)
               ==> (binom:num#num->num)
                   ((SUC:num->num) (n:num),(k:num)) =
                   0) [6]
  proof
    let n be num;
    assume !(k:num).
               (n:num) < (k:num)
               ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [7];
    (SUC:num->num) (n:num) < 0
    ==> (binom:num#num->num) ((SUC:num->num) (n:num),0) = 0 [8]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [binom; ARITH; LT_SUC; LT]),7;
    !(k:num).
        ((SUC:num->num) (n:num) < (k:num)
         ==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) = 0)
        ==> (SUC:num->num) (n:num) < (SUC:num->num) (k:num)
        ==> (binom:num#num->num)
            ((SUC:num->num) (n:num),(SUC:num->num) (k:num)) =
            0 [9]
    proof
      let k be num;
      assume (SUC:num->num) (n:num) < (k:num)
             ==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) =
                 0 [10];
      (n:num) < (k:num)
      ==> (binom:num#num->num) ((n:num),(SUC:num->num) (k:num)) +
          (binom:num#num->num) ((n:num),(k:num)) =
          0 [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "n < k ==> n < SUC(k)"); ARITH]),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [binom; ARITH; LT_SUC; LT]),7,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

let BINOM_REFL = Miz3_inline.prove
 (`!n. binom(n,n) = 1`,
  ("@binding:Library/binomial.ml:19:4:BINOM_REFL:0", {miz|!(n:num). (binom:num#num->num) ((n:num),(n:num)) = 1 [1]
proof
  (binom:num#num->num) (0,0) = 1 [2]
    by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH];
  !(n:num).
      (binom:num#num->num) ((n:num),(n:num)) = 1
      ==> (binom:num#num->num)
          ((SUC:num->num) (n:num),(SUC:num->num) (n:num)) =
          1 [3]
  proof
    let n be num;
    assume (binom:num#num->num) ((n:num),(n:num)) = 1 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINOM_1 = Miz3_inline.prove
 (`!n. binom(n,1) = n`,
  ("@binding:Library/binomial.ml:23:4:BINOM_1:0", {miz|!(n:num). (binom:num#num->num) ((n:num),1) = (n:num) [1]
proof
  (binom:num#num->num) (0,(SUC:num->num) 0) = 0 [2]
    by ASM_REWRITE_TAC [binom];
  !(n:num).
      (binom:num#num->num) ((n:num),(SUC:num->num) 0) = (n:num)
      ==> (binom:num#num->num)
          ((SUC:num->num) (n:num),(SUC:num->num) 0) =
          (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (binom:num#num->num) ((n:num),(SUC:num->num) 0) = (n:num) [4];
    (n:num) + 1 = (SUC:num->num) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [binom]),4,5;
  !(n:num). (binom:num#num->num) ((n:num),(SUC:num->num) 0) = (n:num) [6]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_CONV (parse_term "1")]),6;
|miz}));;

let BINOM_FACT = Miz3_inline.prove
 (`!n k. FACT n * FACT k * binom(n+k,k) = FACT(n + k)`,
  ("@binding:Library/binomial.ml:28:4:BINOM_FACT:0", {miz|!(n:num) (k:num).
    (FACT:num->num) (n:num) *
    (FACT:num->num) (k:num) *
    (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
    (FACT:num->num) ((n:num) + (k:num)) [1]
proof
  !(k:num).
      (FACT:num->num) 0 *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (0 + (k:num),(k:num)) =
      (FACT:num->num) (0 + (k:num)) [2]
    by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL];
  !(n:num).
      (!(k:num).
           (FACT:num->num) (n:num) *
           (FACT:num->num) (k:num) *
           (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
           (FACT:num->num) ((n:num) + (k:num)))
      ==> (!(k:num).
               (FACT:num->num) ((SUC:num->num) (n:num)) *
               (FACT:num->num) (k:num) *
               (binom:num#num->num)
               ((SUC:num->num) (n:num) + (k:num),(k:num)) =
               (FACT:num->num) ((SUC:num->num) (n:num) + (k:num))) [3]
  proof
    let n be num;
    assume !(k:num).
               (FACT:num->num) (n:num) *
               (FACT:num->num) (k:num) *
               (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
               (FACT:num->num) ((n:num) + (k:num)) [4];
    ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
    (FACT:num->num) 0 *
    (binom:num#num->num) ((SUC:num->num) ((n:num) + 0),0) =
    ((n:num) + 0) * (FACT:num->num) ((n:num) + 0) +
    (FACT:num->num) ((n:num) + 0) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom]),4;
    !(k:num).
        ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
        (FACT:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
        ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num))
        ==> ((n:num) * (FACT:num->num) (n:num) +
             (FACT:num->num) (n:num)) *
            (FACT:num->num) ((SUC:num->num) (k:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((n:num) + (SUC:num->num) (k:num)),
             (SUC:num->num) (k:num)) =
            ((n:num) + (SUC:num->num) (k:num)) *
            (FACT:num->num) ((n:num) + (SUC:num->num) (k:num)) +
            (FACT:num->num) ((n:num) + (SUC:num->num) (k:num)) [6]
    proof
      let k be num;
      assume ((n:num) * (FACT:num->num) (n:num) +
              (FACT:num->num) (n:num)) *
             (FACT:num->num) (k:num) *
             (binom:num#num->num)
             ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
             ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
             (FACT:num->num) ((n:num) + (k:num)) [7];
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num))
      ==> (FACT:num->num) (n:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          ((binom:num#num->num)
           ((n:num) + (k:num),(SUC:num->num) (k:num)) +
           (binom:num#num->num) ((n:num) + (k:num),(k:num))) =
          (SUC:num->num) ((n:num) + (k:num)) *
          (FACT:num->num) ((n:num) + (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [8] by CONV_TAC NUM_RING;
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num))
      ==> (FACT:num->num) (n:num) *
          (FACT:num->num) ((SUC:num->num) (k:num)) *
          (binom:num#num->num)
          ((n:num) + (SUC:num->num) (k:num),(SUC:num->num) (k:num)) =
          (FACT:num->num) ((n:num) + (SUC:num->num) (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; FACT; binom]),8;
      (FACT:num->num) (n:num) *
      (FACT:num->num) ((SUC:num->num) (k:num)) *
      (binom:num#num->num)
      ((n:num) + (SUC:num->num) (k:num),(SUC:num->num) (k:num)) =
      (FACT:num->num) ((n:num) + (SUC:num->num) (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,9;
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
      (((binom:num#num->num) ((n:num) + (k:num),(SUC:num->num) (k:num)) +
        (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
       (binom:num#num->num)
       ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
      (((n:num) + (k:num)) *
       (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num))) +
       ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
       (FACT:num->num) ((n:num) + (k:num))) +
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC k")))),4,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom]),4,7,11;
    !(k:num).
        ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
        (FACT:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
        ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINOM_EQ_0 = Miz3_inline.prove
 (`!n k. binom(n,k) = 0 <=> n < k`,
  ("@binding:Library/binomial.ml:35:4:BINOM_EQ_0:0", {miz|!(n:num) (k:num).
    ((binom:num#num->num) ((n:num),(k:num)) = 0) = ((n:num) < (k:num)) [1]
proof
  let n k be num;
  !(d:num). ~((binom:num#num->num) ((d:num) + (k:num),(k:num)) = 0) [2]
  proof
    let d be num;
    (binom:num#num->num) ((d:num) + (k:num),(k:num)) = 0 ==> (F:bool) [3]
    proof
      assume (binom:num#num->num) ((d:num) + (k:num),(k:num)) = 0 [4];
      (FACT:num->num) ((d:num) + (k:num)) =
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num))
      ==> (F:bool) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM LT_NZ; MULT_CLAUSES; FACT_LT]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SYM (SPECL [parse_term "d:num"; parse_term "k:num"] BINOM_FACT))),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (?(d:num). (n:num) = (d:num) + (k:num))
  ==> ~((binom:num#num->num) ((n:num),(k:num)) = 0) [6]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),2;
  (?(d:num). (n:num) = (k:num) + (d:num))
  ==> ~((binom:num#num->num) ((n:num),(k:num)) = 0) [7]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6;
  ~((n:num) < (k:num))
  ==> ~((binom:num#num->num) ((n:num),(k:num)) = 0) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_LT; LE_EXISTS]),7;
  (binom:num#num->num) ((n:num),(k:num)) = 0 ==> (n:num) < (k:num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),8;
  (n:num) < (k:num) ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [10]
    by MESON_TAC [BINOM_LT];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,10;
|miz}));;

let BINOM_PENULT = Miz3_inline.prove
 (`!n. binom(SUC n,n) = SUC n`,
  ("@binding:Library/binomial.ml:44:4:BINOM_PENULT:0", {miz|!(n:num).
    (binom:num#num->num) ((SUC:num->num) (n:num),(n:num)) =
    (SUC:num->num) (n:num) [1]
proof
  (binom:num#num->num) ((SUC:num->num) 0,0) = (SUC:num->num) 0 [2]
    by ASM_REWRITE_TAC [binom; ONE; BINOM_REFL];
  !(n:num).
      (binom:num#num->num) ((SUC:num->num) (n:num),(n:num)) =
      (SUC:num->num) (n:num)
      ==> (binom:num#num->num)
          ((SUC:num->num) ((SUC:num->num) (n:num)),
           (SUC:num->num) (n:num)) =
          (SUC:num->num) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (binom:num#num->num) ((SUC:num->num) (n:num),(n:num)) =
           (SUC:num->num) (n:num) [4];
    (binom:num#num->num) ((n:num),(SUC:num->num) (n:num)) = 0 [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [BINOM_EQ_0; LT]),4;
    (0 + (SUC:num->num) 0) + (SUC:num->num) (n:num) =
    (SUC:num->num) ((SUC:num->num) (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD; ADD_0; ADD_SUC; SUC_INJ]),4;
    ((binom:num#num->num) ((n:num),(SUC:num->num) (n:num)) +
     (SUC:num->num) 0) +
    (SUC:num->num) (n:num) =
    (SUC:num->num) ((SUC:num->num) (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "binom(n,SUC n) = 0") SUBST1_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [binom; ONE; BINOM_REFL]),4,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINOM_GE_TOP = Miz3_inline.prove
 (`!m n. 1 <= m /\ m < n ==> n <= binom(n,m)`,
  ("@binding:Library/binomial.ml:50:4:BINOM_GE_TOP:0", {miz|!(m:num) (n:num).
    1 <= (m:num) /\ (m:num) < (n:num)
    ==> (n:num) <= (binom:num#num->num) ((n:num),(m:num)) [1]
proof
  1 <= 0 /\ 0 < 0 ==> 0 <= 1 [2] by CONV_TAC NUM_REDUCE_CONV;
  1 <= 0 /\ 0 < 0 ==> 0 <= (binom:num#num->num) (0,0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [binom]),2;
  !(n:num).
      (1 <= 0 /\ 0 < (n:num)
       ==> (n:num) <= (binom:num#num->num) ((n:num),0))
      ==> 1 <= 0 /\ 0 < (SUC:num->num) (n:num)
      ==> (SUC:num->num) (n:num) <=
          (binom:num#num->num) ((SUC:num->num) (n:num),0) [4]
  proof
    let n be num;
    assume 1 <= 0 /\ 0 < (n:num)
           ==> (n:num) <= (binom:num#num->num) ((n:num),0) [5];
    1 <= 0 /\ 0 < (SUC:num->num) (n:num)
    ==> (SUC:num->num) (n:num) <= 1 [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [binom]),5,6;
  !(n:num).
      1 <= 0 /\ 0 < (n:num)
      ==> (n:num) <= (binom:num#num->num) ((n:num),0) [7]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  !(m:num).
      (!(n:num).
           1 <= (m:num) /\ (m:num) < (n:num)
           ==> (n:num) <= (binom:num#num->num) ((n:num),(m:num)))
      ==> (!(n:num).
               1 <= (SUC:num->num) (m:num) /\
               (SUC:num->num) (m:num) < (n:num)
               ==> (n:num) <=
                   (binom:num#num->num)
                   ((n:num),(SUC:num->num) (m:num))) [8]
  proof
    let m be num;
    assume !(n:num).
               1 <= (m:num) /\ (m:num) < (n:num)
               ==> (n:num) <= (binom:num#num->num) ((n:num),(m:num)) [9];
    1 <= (SUC:num->num) (m:num) /\ (SUC:num->num) (m:num) < 0
    ==> 0 <= 0 [10]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),9;
    1 <= (SUC:num->num) (m:num) /\ (SUC:num->num) (m:num) < 0
    ==> 0 <= (binom:num#num->num) (0,(SUC:num->num) (m:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [binom]),9,10;
    !(n:num).
        (1 <= (SUC:num->num) (m:num) /\
         (SUC:num->num) (m:num) < (n:num)
         ==> (n:num) <=
             (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)))
        ==> 1 <= (SUC:num->num) (m:num) /\
            (SUC:num->num) (m:num) < (SUC:num->num) (n:num)
        ==> (SUC:num->num) (n:num) <=
            (binom:num#num->num)
            ((SUC:num->num) (n:num),(SUC:num->num) (m:num)) [12]
    proof
      let n be num;
      assume 1 <= (SUC:num->num) (m:num) /\
             (SUC:num->num) (m:num) < (n:num)
             ==> (n:num) <=
                 (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) [13];
      (SUC:num->num) (m:num) < (SUC:num->num) (n:num)
      ==> 1 <= (SUC:num->num) (m:num)
      ==> (SUC:num->num) (n:num) <=
          (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
          (binom:num#num->num) ((n:num),(m:num)) [14]
      proof
        assume (SUC:num->num) (m:num) < (SUC:num->num) (n:num) [15];
        assume 1 <= (SUC:num->num) (m:num) [16];
        (m:num) = 0
        ==> (SUC:num->num) (n:num) <=
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [17]
        proof
          assume (m:num) = 0 [18];
          (SUC:num->num) (n:num) <= (n:num) + 1 [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD1; LE_REFL]),9,13,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [BINOM_1; ARITH_SUC; binom]),9,13,16,15,18,19;
        ~((m:num) = 0)
        ==> (SUC:num->num) (n:num) <=
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [20]
        proof
          assume ~((m:num) = 0) [21];
          1 <= (m:num) /\ (m:num) < (n:num) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),13,16,15,21;
          ~((n:num) < (m:num) + 1) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),13,16,15,21;
          ~((binom:num#num->num) ((n:num),(m:num) + 1) = 0) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [BINOM_EQ_0]),13,16,15,21,23;
          (n:num) <= (binom:num#num->num) ((n:num),(m:num))
          ==> (n:num) + 1 <=
              (binom:num#num->num) ((n:num),(m:num) + 1) +
              (binom:num#num->num) ((n:num),(m:num)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "~(c = 0) ==> n <= b ==> n + 1 <= c + b"))),13,16,15,21,24;
          (1 <= (m:num) /\ (m:num) < (n:num)
           ==> (n:num) <= (binom:num#num->num) ((n:num),(m:num)))
          ==> (n:num) + 1 <=
              (binom:num#num->num) ((n:num),(m:num) + 1) +
              (binom:num#num->num) ((n:num),(m:num)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),13,16,15,21,22,25;
          (n:num) + 1 <=
          (binom:num#num->num) ((n:num),(m:num) + 1) +
          (binom:num#num->num) ((n:num),(m:num)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),9,13,16,15,21,26;
          (SUC:num->num) (n:num) <=
          (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
          (binom:num#num->num) ((n:num),(m:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; LE_REFL]),9,13,16,15,21,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [BINOM_1; ARITH_SUC; binom]),9,13,16,15,21,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = 0")),9,13,16,15,17,20;
      1 <= (SUC:num->num) (m:num) /\
      (SUC:num->num) (m:num) < (SUC:num->num) (n:num)
      ==> (SUC:num->num) (n:num) <=
          (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
          (binom:num#num->num) ((n:num),(m:num)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),9,13,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [binom]),9,13,29;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),9,11,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More potentially useful lemmas.                                           *)
(* ------------------------------------------------------------------------- *)

let BINOM_TOP_STEP = Miz3_inline.prove
 (`!n k. ((n + 1) - k) * binom(n + 1,k) = (n + 1) * binom(n,k)`,
  ("@binding:Library/binomial.ml:64:4:BINOM_TOP_STEP:0", {miz|!(n:num) (k:num).
    (((n:num) + 1) - (k:num)) *
    (binom:num#num->num) ((n:num) + 1,(k:num)) =
    ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [1]
proof
  let n k be num;
  (n:num) < (k:num)
  ==> (((n:num) + 1) - (k:num)) *
      (binom:num#num->num) ((n:num) + 1,(k:num)) =
      ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [2]
  proof
    assume (n:num) < (k:num) [3];
    (n:num) + 1 = (k:num)
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [4]
    proof
      assume (n:num) + 1 = (k:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,5;
    (n:num) + 1 < (k:num)
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [6]
    proof
      assume (n:num) + 1 < (k:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n < k ==> n + 1 = k \\/ n + 1 < k"))))),3,4,6;
  ~((n:num) < (k:num))
  ==> (((n:num) + 1) - (k:num)) *
      (binom:num#num->num) ((n:num) + 1,(k:num)) =
      ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [8]
  proof
    assume ~((n:num) < (k:num)) [9];
    !(d:num).
        ((((k:num) + (d:num)) + 1) - (k:num)) *
        (binom:num#num->num) (((k:num) + (d:num)) + 1,(k:num)) =
        (((k:num) + (d:num)) + 1) *
        (binom:num#num->num) ((k:num) + (d:num),(k:num)) [10]
    proof
      let d be num;
      ~((FACT:num->num) (k:num) = 0)
      ==> ~((FACT:num->num) (d:num) = 0)
      ==> (FACT:num->num) (d:num) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [11]
        by CONV_TAC NUM_RING;
      0 < (FACT:num->num) (k:num)
      ==> 0 < (FACT:num->num) (d:num)
      ==> (FACT:num->num) (d:num) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_NZ]),11;
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
      (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [13] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t FACT_LT))
  [parse_term "d:num"; parse_term "k:num"]),12;
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
      (FACT:num->num) ((d:num) + (k:num))
      ==> (FACT:num->num) ((d:num) + 1) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
          (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
          ((k:num) + (d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num),(k:num)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; FACT; ADD_AC]),13;
      (FACT:num->num) ((d:num) + 1) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
      (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
          ((k:num) + (d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num),(k:num)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d:num"; parse_term "k:num"] BINOM_FACT)),14;
      ((d:num) + 1) *
      (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
      ((k:num) + (d:num) + 1) *
      (binom:num#num->num) ((k:num) + (d:num),(k:num)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d + 1"; parse_term "k:num"] BINOM_FACT)),15;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; ADD_SUB; ADD_SUB2]),16;
    (?(d:num). (n:num) = (k:num) + (d:num))
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),10;
    (((n:num) + 1) - (k:num)) *
    (binom:num#num->num) ((n:num) + 1,(k:num)) =
    ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (REWRITE_RULE [NOT_LT; LE_EXISTS]))),9,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < k:num")),2,8;
|miz}));;

let BINOM_BOTTOM_STEP = Miz3_inline.prove
 (`!n k. (k + 1) * binom(n,k + 1) = (n - k) * binom(n,k)`,
  ("@binding:Library/binomial.ml:80:4:BINOM_BOTTOM_STEP:0", {miz|!(n:num) (k:num).
    ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
    ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [1]
proof
  let n k be num;
  (n:num) < (k:num) + 1
  ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
      ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [2]
  proof
    assume (n:num) < (k:num) + 1 [3];
    (n:num) = (k:num)
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [4]
    proof
      assume (n:num) = (k:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,5;
    (n:num) < (k:num)
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [6]
    proof
      assume (n:num) < (k:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n < k + 1 ==> n = k \\/ n < k"))))),3,4,6;
  ~((n:num) < (k:num) + 1)
  ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
      ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [8]
  proof
    assume ~((n:num) < (k:num) + 1) [9];
    !(d:num).
        ((k:num) + 1) *
        (binom:num#num->num) (((k:num) + 1) + (d:num),(k:num) + 1) =
        ((((k:num) + 1) + (d:num)) - (k:num)) *
        (binom:num#num->num) (((k:num) + 1) + (d:num),(k:num)) [10]
    proof
      let d be num;
      ~((FACT:num->num) (k:num) = 0)
      ==> ~((FACT:num->num) (d:num) = 0)
      ==> (FACT:num->num) (d:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [11]
        by CONV_TAC NUM_RING;
      0 < (FACT:num->num) (k:num)
      ==> 0 < (FACT:num->num) (d:num)
      ==> (FACT:num->num) (d:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_NZ]),11;
      (FACT:num->num) (d:num) *
      ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
      (binom:num#num->num)
      ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
      (SUC:num->num) ((d:num) + (k:num)) *
      (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [13] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t FACT_LT))
  [parse_term "d:num"; parse_term "k:num"]),12;
      (FACT:num->num) (d:num) *
      (FACT:num->num) ((k:num) + 1) *
      (binom:num#num->num) ((d:num) + (k:num) + 1,(k:num) + 1) =
      (FACT:num->num) ((d:num) + (k:num) + 1)
      ==> (FACT:num->num) ((d:num) + 1) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
          (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((k:num) + 1) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
          (1 + (d:num)) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; FACT; ADD_AC]),13;
      (FACT:num->num) ((d:num) + 1) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
      (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((k:num) + 1) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
          (1 + (d:num)) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d:num"; parse_term "k + 1"] BINOM_FACT)),14;
      ((k:num) + 1) *
      (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
      (1 + (d:num)) *
      (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d + 1"; parse_term "k:num"] BINOM_FACT)),15;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; ADD_SUB; ADD_SUB2]),16;
    (?(d:num). (n:num) = ((k:num) + 1) + (d:num))
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),10;
    ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
    ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (REWRITE_RULE [NOT_LT; LE_EXISTS]))),9,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < k + 1")),2,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The "number of combinations", number of size-m subsets of a size-n set.   *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_RESTRICTED_POWERSET = Miz3_inline.prove
 (`!n m s:A->bool.
        s HAS_SIZE n ==> {t | t SUBSET s /\ t HAS_SIZE m} HAS_SIZE binom(n,m)`,
  ("@binding:Library/binomial.ml:100:4:HAS_SIZE_RESTRICTED_POWERSET:0", {miz|!(n:num) (m:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num)
    ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
        (binom:num#num->num) ((n:num),(m:num)) [1]
proof
  !(m:num) (s:A->bool).
      (s:A->bool) HAS_SIZE (m:num)
      ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE 0} HAS_SIZE
          1 [2]
  proof
    let m be num;
    let s be A->bool;
    assume (s:A->bool) HAS_SIZE (m:num) [3];
    !(x:A->bool).
        ((x:A->bool) SUBSET (s:A->bool) /\ (x:A->bool) = {}) =
        (!(x':A). ~((x':A) IN (x:A->bool))) [4]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),3;
    !(x:A->bool).
        ((x:A->bool) SUBSET (s:A->bool) /\ (x:A->bool) HAS_SIZE 0) =
        (!(x':A). ((x':A) IN (x:A->bool)) = ((x':A) IN {})) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IN_EMPTY; HAS_SIZE_0]),3,4;
    {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                   (t:A->bool) HAS_SIZE 0} =
    {{}} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM]),3,5;
    ?(a:A->bool).
        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE 0} =
        {(a:A->bool)} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC HAS_SIZE_CONV),3,7;
  !(k:num) (s:A->bool).
      (s:A->bool) = {}
      ==> {(t:A->bool) | (t:A->bool) = {} /\
                         ~((t:A->bool) = {}) /\
                         (!(a:A).
                              (a:A) IN (t:A->bool)
                              ==> (t:A->bool) DELETE (a:A) HAS_SIZE
                                  (k:num))} =
          {} [8] by SET_TAC [];
  !(k:num) (s:A->bool).
      (s:A->bool) HAS_SIZE 0
      ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE (SUC:num->num) (k:num)} HAS_SIZE
          0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [HAS_SIZE_0; SUBSET_EMPTY; HAS_SIZE_SUC]),8;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(num->bool)->bool)
     (\(m :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((A->bool)->bool)->bool)
           (\(s :A->bool).
            ((((==>) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (n :num)))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t :A->bool)) ((SUC :num->num) (m :num)))))
                    (t :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (n :num))
                ((SUC :num->num) (m :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              (n :num)))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      (m :num)))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((SUC :num->num) (n :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (m :num))))) (t :A->bool)))))))
           ((((+) :num->num->num)
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (n :num))
               ((SUC :num->num) (m :num)))))
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (n :num)) (m :num))))))))))))) [10]
  proof
    let n m be num;
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (n :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   (m :num)))) (t :A->bool)))))))
          ((binom :num#num->num)
           ((((,) :num->num->num#num) (n :num)) (m :num))))))))
     ((((==>) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (n :num)))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (m :num))))) (t :A->bool)))))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) (n :num))
             ((SUC :num->num) (m :num)))))))))
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
           ((SUC :num->num) (n :num))))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((SUC :num->num) (m :num))))) (t :A->bool)))))))
          ((((+) :num->num->num)
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (n :num))
              ((SUC :num->num) (m :num)))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) (n :num)) (m :num)))))))))) [11]
    proof
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num)
                 ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                    (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
                     (binom:num#num->num) ((n:num),(m:num)) [12];
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num)
                 ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                    (t:A->bool) HAS_SIZE
                                    (SUC:num->num) (m:num)} HAS_SIZE
                     (binom:num#num->num)
                     ((n:num),(SUC:num->num) (m:num)) [13];
      !(s:A->bool).
          (s:A->bool) HAS_SIZE (SUC:num->num) (n:num)
          ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                             (t:A->bool) HAS_SIZE
                             (SUC:num->num) (m:num)} HAS_SIZE
              (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
              (binom:num#num->num) ((n:num),(m:num)) [14]
      proof
        let s be A->bool;
        !(a:A) (t:A->bool).
            (t:A->bool) HAS_SIZE (n:num) /\
            ~((a:A) IN (t:A->bool)) /\
            (s:A->bool) = (a:A) INSERT (t:A->bool)
            ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                               (t:A->bool) HAS_SIZE
                               (SUC:num->num) (m:num)} HAS_SIZE
                (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
                (binom:num#num->num) ((n:num),(m:num)) [15]
        proof
          let a be A;
          let t be A->bool;
          (s:A->bool) = (a:A) INSERT (t:A->bool)
          ==> ~((a:A) IN (t:A->bool))
          ==> (t:A->bool) HAS_SIZE (n:num)
          ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                             (t:A->bool) HAS_SIZE
                             (SUC:num->num) (m:num)} HAS_SIZE
              (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
              (binom:num#num->num) ((n:num),(m:num)) [16]
          proof
            assume (s:A->bool) = (a:A) INSERT (t:A->bool) [17];
            assume ~((a:A) IN (t:A->bool)) [18];
            assume (t:A->bool) HAS_SIZE (n:num) [19];
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :A->(A->bool)->bool) (a :A)) (t :A->bool))))
             (((!) :((A->bool)->bool)->bool)
              (\(x :A->bool).
               (((!) :((A->bool)->bool)->bool)
                (\(y :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (x :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t' :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t' :A->bool)) (t :A->bool)))
                             ((((HAS_SIZE) :(A->bool)->num->bool)
                               (t' :A->bool)) (m :num))))
                           (t' :A->bool))))))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (y :A->bool))
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t' :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t' :A->bool)) (t :A->bool)))
                              ((((HAS_SIZE) :(A->bool)->num->bool)
                                (t' :A->bool)) (m :num))))
                            (t' :A->bool))))))))
                     ((((=) :(A->bool)->(A->bool)->bool)
                       ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                        (x :A->bool)))
                      ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                       (y :A->bool))))))
                  ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                   (y :A->bool)))))))) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),13,12,19;
            (((!) :((A->bool)->bool)->bool)
             (\(x :A->bool).
              (((!) :((A->bool)->bool)->bool)
               (\(y :A->bool).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (x :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(t' :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(A->bool)->(A->bool)->bool)
                               (t' :A->bool)) (t :A->bool)))
                            ((((HAS_SIZE) :(A->bool)->num->bool)
                              (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (y :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t' :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t' :A->bool)) (t :A->bool)))
                             ((((HAS_SIZE) :(A->bool)->num->bool)
                               (t' :A->bool)) (m :num))))
                           (t' :A->bool))))))))
                    ((((=) :(A->bool)->(A->bool)->bool)
                      ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                       (x :A->bool)))
                     ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                      (y :A->bool))))))
                 ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                  (y :A->bool))))))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a:A IN t)")),13,12,19,18,20;
            ((((/\) :bool->bool->bool)
              (((!) :((A->bool)->bool)->bool)
               (\(x :A->bool).
                (((!) :((A->bool)->bool)->bool)
                 (\(y :A->bool).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (x :A->bool))
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t' :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t' :A->bool)) (t :A->bool)))
                              ((((HAS_SIZE) :(A->bool)->num->bool)
                                (t' :A->bool)) (m :num))))
                            (t' :A->bool))))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                         (y :A->bool))
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t' :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (t' :A->bool)) (t :A->bool)))
                               ((((HAS_SIZE) :(A->bool)->num->bool)
                                 (t' :A->bool)) (m :num))))
                             (t' :A->bool))))))))
                      ((((=) :(A->bool)->(A->bool)->bool)
                        ((\(t' :A->bool).
                          ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                           (t' :A->bool))) (x :A->bool)))
                       ((\(t' :A->bool).
                         ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                          (t' :A->bool))) (y :A->bool))))))
                   ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                    (y :A->bool))))))))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) (m :num)))) (t' :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (n :num)) (m :num))))) [22]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),13,12,19,18,21;
            (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
            (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(m:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),13,12,19,18,22;
            ~((a:A) IN (t:A->bool))
            ==> (!(x:A->bool).
                     ~(((x:A->bool) SUBSET (t:A->bool) /\
                        ~((x:A->bool) = {}) /\
                        (!(a:A).
                             (a:A) IN (x:A->bool)
                             ==> (x:A->bool) DELETE (a:A) HAS_SIZE
                                 (m:num))) /\
                       (?(x':A->bool).
                            (x:A->bool) = (a:A) INSERT (x':A->bool) /\
                            (x':A->bool) SUBSET (t:A->bool) /\
                            (x':A->bool) HAS_SIZE (m:num)))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),13,12,19;
            !(x:A->bool).
                ~(((x:A->bool) SUBSET (t:A->bool) /\
                   ~((x:A->bool) = {}) /\
                   (!(a:A).
                        (a:A) IN (x:A->bool)
                        ==> (x:A->bool) DELETE (a:A) HAS_SIZE (m:num))) /\
                  (?(x':A->bool).
                       (x:A->bool) = (a:A) INSERT (x':A->bool) /\
                       (x':A->bool) SUBSET (t:A->bool) /\
                       (x':A->bool) HAS_SIZE (m:num))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a:A IN t)")),13,12,19,18,24;
            !(x:A->bool).
                ~((x:A->bool) IN
                  {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                                  (t':A->bool) HAS_SIZE
                                  (SUC:num->num) (m:num)} /\
                  (x:A->bool) IN
                  (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                  (\(t':A->bool). (a:A) INSERT (t':A->bool))
                  {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                                  (t':A->bool) HAS_SIZE (m:num)}) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; HAS_SIZE_SUC]),13,12,19,18,25;
            (DISJOINT:((A->bool)->bool)->((A->bool)->bool)->bool)
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)}
            ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)}) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]),13,12,19,18,26;
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                  (\(t' :A->bool).
                   ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                    (t' :A->bool))))
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t' :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t' :A->bool)) (t :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (n :num)) (m :num)))))
             (((DISJOINT :((A->bool)->bool)->((A->bool)->bool)->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) ((SUC :num->num) (m :num)))))
                    (t' :A->bool)))))))
              (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                (\(t' :A->bool).
                 ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                  (t' :A->bool))))
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) (m :num)))) (t' :A->bool))))))))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),13,12,19,18,23,27;
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) ((SUC :num->num) (m :num)))))
                     (t' :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (n :num))
                 ((SUC :num->num) (m :num))))))
             ((((/\) :bool->bool->bool)
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                   (\(t' :A->bool).
                    ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                     (t' :A->bool))))
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(t' :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t' :A->bool)) (t :A->bool)))
                         ((((HAS_SIZE) :(A->bool)->num->bool)
                           (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (n :num)) (m :num)))))
              (((DISJOINT :((A->bool)->bool)->((A->bool)->bool)->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) ((SUC :num->num) (m :num)))))
                     (t' :A->bool)))))))
               (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (\(t' :A->bool).
                  ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                   (t' :A->bool))))
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) (m :num)))) (t' :A->bool)))))))))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),13,12,19,18,28;
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)} UNION
            (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
            (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNION),13,12,19,18,29;
            {(t':A->bool) | (t':A->bool) SUBSET
                            (a:A) INSERT (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let binom_induct =\n  prove\n    ((parse_term\n        \"!P. (!n. P n 0) /\\\\\\n         (!k. P 0 (SUC k)) /\\\\\\n         (!n k. P n (SUC k) /\\\\ P n k ==> P (SUC n) (SUC k))\\n         ==> !m n. P m n\"),\n      (then_ (then_ (then_ GEN_TAC STRIP_TAC) (REPEAT INDUCT_TAC))\n         (ASM_MESON_TAC [])))\nand setstep_lemma =\n  prove\n    ((parse_term\n        \"~(a IN t)\\n     ==> {u | u SUBSET (a:A INSERT t) /\\\\ u HAS_SIZE (SUC m)} =\\n         {u | u SUBSET t /\\\\ u HAS_SIZE (SUC m)} UNION\\n         IMAGE (\\\\u. a INSERT u) {u | u SUBSET t /\\\\ u HAS_SIZE m}\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (REWRITE_TAC\n                                    [REWRITE_RULE [EXTENSION; IN_ELIM_THM]\n                                       POWERSET_CLAUSES]) (REPEAT STRIP_TAC))\n                              (REWRITE_TAC\n                                 [IN_ELIM_THM;\n                                 SET_RULE\n                                   (parse_term\n                                      \"{y | y IN t UNION IMAGE f s /\\\\ P y} =\\n      {y | y IN t /\\\\ P y} UNION IMAGE f {x | x IN s /\\\\ P(f x)}\")]))\n                           AP_TERM_TAC) AP_TERM_TAC)\n                     (REWRITE_TAC [HAS_SIZE; FINITE_INSERT]))\n                  (ONCE_REWRITE_TAC\n                     [TAUT (parse_term \"p /\\\\ q /\\\\ r <=> ~(p /\\\\ q ==> ~r)\")]))\n               (SIMP_TAC [CARD_CLAUSES])) (MP_TAC SUC_INJ)) (ASM SET_TAC []))) in\nASM_SIMP_TAC [setstep_lemma]"),13,12,19,18,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),13,12,19,18,17,31;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),13,12,16;
        (?(a:A) (t:A->bool).
             (t:A->bool) HAS_SIZE (n:num) /\
             ~((a:A) IN (t:A->bool)) /\
             (s:A->bool) = (a:A) INSERT (t:A->bool))
        ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                           (t:A->bool) HAS_SIZE (SUC:num->num) (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),13,12,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [HAS_SIZE_CLAUSES]),13,12,32;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),13,12,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  (((!) :(num->bool)->bool)
   (\(m :num).
    (((!) :(num->bool)->bool)
     (\(k :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((A->bool)->bool)->bool)
           (\(s :A->bool).
            ((((==>) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (m :num)))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t :A->bool)) ((SUC :num->num) (k :num)))))
                    (t :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (m :num))
                ((SUC :num->num) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              (m :num)))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      (k :num)))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((SUC :num->num) (m :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((((+) :num->num->num)
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (m :num))
               ((SUC :num->num) (k :num)))))
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (k :num))))))))))))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "m:num"]),10;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (m :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((NUMERAL :num->num) (_0 :num))))) (t :A->bool)))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(k :num).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((NUMERAL :num->num) (_0 :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((NUMERAL :num->num) (_0 :num)))))))))
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :((A->bool)->bool)->bool)
             (\(s :A->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                 (m :num)))
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) ((SUC :num->num) (k :num)))))
                      (t :A->bool)))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (m :num))
                  ((SUC :num->num) (k :num)))))))))
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                (m :num)))
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t :A->bool)) (k :num)))) (t :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              ((SUC :num->num) (m :num))))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      ((SUC :num->num) (k :num))))) (t :A->bool)))))))
             ((((+) :num->num->num)
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num))
                 ((SUC :num->num) (k :num)))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (m :num)) (k :num))))))))))))))) [34]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,9,33;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (m :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((NUMERAL :num->num) (_0 :num))))) (t :A->bool)))))))
          ((binom :num#num->num)
           ((((,) :num->num->num#num) (m :num))
            ((NUMERAL :num->num) (_0 :num)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(k :num).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((NUMERAL :num->num) (_0 :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
             ((SUC :num->num) (k :num)))))))))))
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :((A->bool)->bool)->bool)
             (\(s :A->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                 (m :num)))
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) ((SUC :num->num) (k :num)))))
                      (t :A->bool)))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (m :num))
                  ((SUC :num->num) (k :num)))))))))
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                (m :num)))
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t :A->bool)) (k :num)))) (t :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              ((SUC :num->num) (m :num))))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      ((SUC :num->num) (k :num))))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) ((SUC :num->num) (m :num)))
               ((SUC :num->num) (k :num))))))))))))))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [binom]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let binom_induct =\n  prove\n    ((parse_term\n        \"!P. (!n. P n 0) /\\\\\\n         (!k. P 0 (SUC k)) /\\\\\\n         (!n k. P n (SUC k) /\\\\ P n k ==> P (SUC n) (SUC k))\\n         ==> !m n. P m n\"),\n      (then_ (then_ (then_ GEN_TAC STRIP_TAC) (REPEAT INDUCT_TAC))\n         (ASM_MESON_TAC [])))\nand setstep_lemma =\n  prove\n    ((parse_term\n        \"~(a IN t)\\n     ==> {u | u SUBSET (a:A INSERT t) /\\\\ u HAS_SIZE (SUC m)} =\\n         {u | u SUBSET t /\\\\ u HAS_SIZE (SUC m)} UNION\\n         IMAGE (\\\\u. a INSERT u) {u | u SUBSET t /\\\\ u HAS_SIZE m}\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (REWRITE_TAC\n                                    [REWRITE_RULE [EXTENSION; IN_ELIM_THM]\n                                       POWERSET_CLAUSES]) (REPEAT STRIP_TAC))\n                              (REWRITE_TAC\n                                 [IN_ELIM_THM;\n                                 SET_RULE\n                                   (parse_term\n                                      \"{y | y IN t UNION IMAGE f s /\\\\ P y} =\\n      {y | y IN t /\\\\ P y} UNION IMAGE f {x | x IN s /\\\\ P(f x)}\")]))\n                           AP_TERM_TAC) AP_TERM_TAC)\n                     (REWRITE_TAC [HAS_SIZE; FINITE_INSERT]))\n                  (ONCE_REWRITE_TAC\n                     [TAUT (parse_term \"p /\\\\ q /\\\\ r <=> ~(p /\\\\ q ==> ~r)\")]))\n               (SIMP_TAC [CARD_CLAUSES])) (MP_TAC SUC_INJ)) (ASM SET_TAC []))) in\nMATCH_MP_TAC binom_induct"),35;
|miz}));;

let CARD_RESTRICTED_POWERSET = Miz3_inline.prove
 (`!s k. FINITE s ==> CARD {t | t SUBSET s /\ t HAS_SIZE k} = binom(CARD s,k)`,
  ("@binding:Library/binomial.ml:141:4:CARD_RESTRICTED_POWERSET:0", {miz|!(s:?143679->bool) (k:num).
    (FINITE:(?143679->bool)->bool) (s:?143679->bool)
    ==> (CARD:((?143679->bool)->bool)->num)
        {(t:?143679->bool) | (t:?143679->bool) SUBSET (s:?143679->bool) /\
                             (t:?143679->bool) HAS_SIZE (k:num)} =
        (binom:num#num->num)
        ((CARD:(?143679->bool)->num) (s:?143679->bool),(k:num)) [1]
proof
  let s be ?143679->bool;
  let k be num;
  ((((==>) :bool->bool->bool)
    ((((HAS_SIZE) :((?143679->bool)->bool)->num->bool)
      ((GSPEC :((?143679->bool)->bool)->(?143679->bool)->bool)
       (\(v :?143679->bool).
        (((?) :((?143679->bool)->bool)->bool)
         (\(t :?143679->bool).
          ((((SETSPEC :(?143679->bool)->bool->(?143679->bool)->bool)
             (v :?143679->bool))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(?143679->bool)->(?143679->bool)->bool)
                (t :?143679->bool)) (s :?143679->bool)))
             ((((HAS_SIZE) :(?143679->bool)->num->bool)
               (t :?143679->bool)) (k :num)))) (t :?143679->bool)))))))
     ((binom :num#num->num)
      ((((,) :num->num->num#num)
        ((CARD :(?143679->bool)->num) (s :?143679->bool))) (k :num)))))
   ((((=) :num->num->bool)
     ((CARD :((?143679->bool)->bool)->num)
      ((GSPEC :((?143679->bool)->bool)->(?143679->bool)->bool)
       (\(v :?143679->bool).
        (((?) :((?143679->bool)->bool)->bool)
         (\(t :?143679->bool).
          ((((SETSPEC :(?143679->bool)->bool->(?143679->bool)->bool)
             (v :?143679->bool))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(?143679->bool)->(?143679->bool)->bool)
                (t :?143679->bool)) (s :?143679->bool)))
             ((((HAS_SIZE) :(?143679->bool)->num->bool)
               (t :?143679->bool)) (k :num)))) (t :?143679->bool))))))))
    ((binom :num#num->num)
     ((((,) :num->num->num#num)
       ((CARD :(?143679->bool)->num) (s :?143679->bool))) (k :num))))) [2]
    by SIMP_TAC [HAS_SIZE];
  (s:?143679->bool) HAS_SIZE
  (CARD:(?143679->bool)->num) (s:?143679->bool)
  ==> (CARD:((?143679->bool)->bool)->num)
      {(t:?143679->bool) | (t:?143679->bool) SUBSET (s:?143679->bool) /\
                           (t:?143679->bool) HAS_SIZE (k:num)} =
      (binom:num#num->num)
      ((CARD:(?143679->bool)->num) (s:?143679->bool),(k:num)) [3] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "k:num")))
     (MATCH_MP HAS_SIZE_RESTRICTED_POWERSET))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_HAS_SIZE]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Binomial expansion.                                                       *)
(* ------------------------------------------------------------------------- *)

let BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n x y.
      (x + y) EXP n = nsum(0..n) (\k. binom(n,k) * x EXP k * y EXP (n - k))`,
  ("@binding:Library/binomial.ml:151:4:BINOMIAL_THEOREM:0", {miz|!(n:num) (x:num) (y:num).
    ((x:num) + (y:num)) EXP (n:num) =
    (nsum:(num->bool)->(num->num)->num) (0..(n:num))
    (\(k:num).
         (binom:num#num->num) ((n:num),(k:num)) *
         (x:num) EXP (k:num) *
         (y:num) EXP ((n:num) - (k:num))) [1]
proof
  !(x:num) (y:num).
      ((x:num) + (y:num)) EXP 0 =
      (nsum:(num->bool)->(num->num)->num) (0..0)
      (\(k:num).
           (binom:num#num->num) (0,(k:num)) *
           (x:num) EXP (k:num) *
           (y:num) EXP (0 - (k:num))) [2]
  proof
    let x y be num;
    1 =
    (nsum:(num->bool)->(num->num)->num) (0..0)
    (\(k:num).
         (binom:num#num->num) (0,(k:num)) *
         (x:num) EXP (k:num) *
         (y:num) EXP (0 - (k:num))) [3]
      by REWRITE_TAC [NSUM_SING_NUMSEG; binom; SUB_REFL; EXP; MULT_CLAUSES];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [EXP]),3;
  !(n:num).
      (!(x:num) (y:num).
           ((x:num) + (y:num)) EXP (n:num) =
           (nsum:(num->bool)->(num->num)->num) (0..(n:num))
           (\(k:num).
                (binom:num#num->num) ((n:num),(k:num)) *
                (x:num) EXP (k:num) *
                (y:num) EXP ((n:num) - (k:num))))
      ==> (!(x:num) (y:num).
               ((x:num) + (y:num)) EXP (SUC:num->num) (n:num) =
               (nsum:(num->bool)->(num->num)->num)
               (0..(SUC:num->num) (n:num))
               (\(k:num).
                    (binom:num#num->num)
                    ((SUC:num->num) (n:num),(k:num)) *
                    (x:num) EXP (k:num) *
                    (y:num) EXP ((SUC:num->num) (n:num) - (k:num)))) [4]
  proof
    let n be num;
    assume !(x:num) (y:num).
               ((x:num) + (y:num)) EXP (n:num) =
               (nsum:(num->bool)->(num->num)->num) (0..(n:num))
               (\(k:num).
                    (binom:num#num->num) ((n:num),(k:num)) *
                    (x:num) EXP (k:num) *
                    (y:num) EXP ((n:num) - (k:num))) [5];
    !(x:num) (y:num).
        ((x:num) + (y:num)) EXP (SUC:num->num) (n:num) =
        (nsum:(num->bool)->(num->num)->num) (0..(SUC:num->num) (n:num))
        (\(k:num).
             (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) *
             (x:num) EXP (k:num) *
             (y:num) EXP ((SUC:num->num) (n:num) - (k:num))) [6]
    proof
      let x y be num;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (x:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_AC; SUB_SUC]),5;
      (y:num) * (y:num) EXP (n:num) +
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) * (y:num) EXP (n:num) +
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           (x:num) EXP (i:num) *
           (y:num) *
           (y:num) EXP ((n:num) - (i:num))) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_AC]),5;
      (y:num) * (y:num) EXP (n:num) +
      (nsum:(num->bool)->(num->num)->num) (1..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) * (y:num) EXP (n:num) +
      (nsum:(num->bool)->(num->num)->num) ((SUC:num->num) 0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           (x:num) EXP (i:num) *
           (y:num) EXP ((SUC:num->num) (n:num) - (i:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ARITH; ARITH_RULE (parse_term "k <= n ==> SUC n - k = SUC(n - k)"); EXP]),5,8;
      (y:num) *
      (binom:num#num->num) ((n:num),0) *
      (x:num) EXP 0 *
      (y:num) EXP ((n:num) - 0) +
      (nsum:(num->bool)->(num->num)->num) (0 + 1..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) ((SUC:num->num) 0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           (x:num) EXP (i:num) *
           (y:num) EXP ((SUC:num->num) (n:num) - (i:num))) +
      (binom:num#num->num) ((n:num),(SUC:num->num) (n:num)) *
      (x:num) EXP (SUC:num->num) (n:num) *
      (y:num) EXP ((SUC:num->num) (n:num) - (SUC:num->num) (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [BINOM_LT; LT; MULT_CLAUSES; ADD_CLAUSES; SUB_0; EXP; binom]),5,9;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) ((SUC:num->num) 0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           (x:num) EXP (i:num) *
           (y:num) EXP ((SUC:num->num) (n:num) - (i:num))) +
      (binom:num#num->num) ((n:num),(SUC:num->num) (n:num)) *
      (x:num) EXP (SUC:num->num) (n:num) *
      (y:num) EXP ((SUC:num->num) (n:num) - (SUC:num->num) (n:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0]),5,10;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP ((n:num) + 1) +
      (nsum:(num->bool)->(num->num)->num) (0 + 1..(n:num) + 1)
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           (x:num) EXP (i:num) *
           (y:num) EXP (((n:num) + 1) - (i:num))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NSUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0]),5,11;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(SUC:num->num) (i:num)) *
           (x:num) EXP (SUC:num->num) (i:num) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ADD1;
  SYM (REWRITE_CONV [NSUM_OFFSET] (parse_term "nsum(m+1..n+1) (\\i. f i)"))]),5,12;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(SUC:num->num) (i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM EXP]),5,13;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (x:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) /\
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(SUC:num->num) (i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [15]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,7,14;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (x:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           (y:num) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      (y:num) EXP (SUC:num->num) (n:num) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(SUC:num->num) (i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num),(i:num)) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "a:num = e /\\ b = c + d ==> a + b = c + d + e"))),5,15;
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(x':num).
           ((x:num) + (y:num)) *
           (binom:num#num->num) ((n:num),(x':num)) *
           (x:num) EXP (x':num) *
           (y:num) EXP ((n:num) - (x':num))) =
      1 * 1 * (y:num) EXP ((SUC:num->num) (n:num) - 0) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           ((binom:num#num->num) ((n:num),(SUC:num->num) (i:num)) +
            (binom:num#num->num) ((n:num),(i:num))) *
           ((x:num) * (x:num) EXP (i:num)) *
           (y:num) EXP
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_ADD_DISTRIB; NSUM_ADD_NUMSEG; MULT_CLAUSES; SUB_0]),5,16;
      ((x:num) + (y:num)) *
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(k:num).
           (binom:num#num->num) ((n:num),(k:num)) *
           (x:num) EXP (k:num) *
           (y:num) EXP ((n:num) - (k:num))) =
      (binom:num#num->num) ((n:num) + 1,0) *
      (x:num) EXP 0 *
      (y:num) EXP (((n:num) + 1) - 0) +
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(i:num).
           (binom:num#num->num) ((n:num) + 1,(i:num) + 1) *
           (x:num) EXP ((i:num) + 1) *
           (y:num) EXP (((n:num) + 1) - ((i:num) + 1))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP; binom; GSYM ADD1; GSYM NSUM_LMUL]),5,17;
      ((x:num) + (y:num)) *
      (nsum:(num->bool)->(num->num)->num) (0..(n:num))
      (\(k:num).
           (binom:num#num->num) ((n:num),(k:num)) *
           (x:num) EXP (k:num) *
           (y:num) EXP ((n:num) - (k:num))) =
      (nsum:(num->bool)->(num->num)->num) (0..(SUC:num->num) (n:num))
      (\(k:num).
           (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) *
           (x:num) EXP (k:num) *
           (y:num) EXP ((SUC:num->num) (n:num) - (k:num))) [19] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [NSUM_CLAUSES_LEFT;
  ADD1;
  ARITH_RULE (parse_term "0 <= n + 1");
  NSUM_OFFSET]),5,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXP]),5,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing for the reals.                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n x y.
     (x + y) pow n = sum(0..n) (\k. &(binom(n,k)) * x pow k * y pow (n - k))`,
  ("@binding:Library/binomial.ml:172:4:REAL_BINOMIAL_THEOREM:0", {miz|!(n:num) (x:real) (y:real).
    (real_pow:real->num->real)
    ((real_add:real->real->real) (x:real) (y:real))
    (n:num) =
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (x:real) (k:num))
         ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) [1]
proof
  !(x:real) (y:real).
      (real_pow:real->num->real)
      ((real_add:real->real->real) (x:real) (y:real))
      0 =
      (sum:(num->bool)->(num->real)->real) (0..0)
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num) (0,(k:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (k:num))
           ((real_pow:real->num->real) (y:real) (0 - (k:num))))) [2]
  proof
    let x y be real;
    (real_of_num:num->real)1 =
    (sum:(num->bool)->(num->real)->real) (0..0)
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num) (0,(k:num))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (x:real) (k:num))
         ((real_pow:real->num->real) (y:real) (0 - (k:num))))) [3]
      by REWRITE_TAC [SUM_SING_NUMSEG; binom; SUB_REFL; real_pow; REAL_MUL_LID];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [real_pow]),3;
  !(n:num).
      (!(x:real) (y:real).
           (real_pow:real->num->real)
           ((real_add:real->real->real) (x:real) (y:real))
           (n:num) =
           (sum:(num->bool)->(num->real)->real) (0..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((n:num),(k:num))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                ((real_pow:real->num->real) (y:real)
                ((n:num) - (k:num))))))
      ==> (!(x:real) (y:real).
               (real_pow:real->num->real)
               ((real_add:real->real->real) (x:real) (y:real))
               ((SUC:num->num) (n:num)) =
               (sum:(num->bool)->(num->real)->real)
               (0..(SUC:num->num) (n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((binom:num#num->num)
                                            ((SUC:num->num) (n:num),
                                             (k:num))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (k:num))
                    ((real_pow:real->num->real) (y:real)
                    ((SUC:num->num) (n:num) - (k:num)))))) [4]
  proof
    let n be num;
    assume !(x:real) (y:real).
               (real_pow:real->num->real)
               ((real_add:real->real->real) (x:real) (y:real))
               (n:num) =
               (sum:(num->bool)->(num->real)->real) (0..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((real_of_num:num->real)((binom:num#num->num)
                                            ((n:num),(k:num))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (k:num))
                    ((real_pow:real->num->real) (y:real)
                    ((n:num) - (k:num))))) [5];
    !(x:real) (y:real).
        (real_pow:real->num->real)
        ((real_add:real->real->real) (x:real) (y:real))
        ((SUC:num->num) (n:num)) =
        (sum:(num->bool)->(num->real)->real)
        (0..(SUC:num->num) (n:num))
        (\(k:num).
             (real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((SUC:num->num) (n:num),(k:num))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) (k:num))
             ((real_pow:real->num->real) (y:real)
             ((SUC:num->num) (n:num) - (k:num))))) [6]
    proof
      let x y be real;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))) [7]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [REAL_MUL_AC; SUB_SUC]),5;
      (real_add:real->real->real)
      ((real_mul:real->real->real) (y:real)
      ((real_pow:real->num->real) (y:real) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (1..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num))))))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) (y:real)
      ((real_pow:real->num->real) (y:real) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (1..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (i:num))
           ((real_mul:real->real->real) (y:real)
           ((real_pow:real->num->real) (y:real) ((n:num) - (i:num))))))) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_MUL_AC]),5;
      (real_add:real->real->real)
      ((real_mul:real->real->real) (y:real)
      ((real_pow:real->num->real) (y:real) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (0 + 1..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num))))))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) (y:real)
      ((real_pow:real->num->real) (y:real) (n:num)))
      ((sum:(num->bool)->(num->real)->real) ((SUC:num->num) 0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (i:num))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (i:num)))))) [9] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ARITH;
  ARITH_RULE (parse_term "k <= n ==> SUC n - k = SUC(n - k)");
  real_pow]),5,8;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((SUC:num->num) (n:num)))
      ((real_add:real->real->real)
       ((sum:(num->bool)->(num->real)->real)
        ((SUC:num->num) 0..(n:num))
       (\(i:num).
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(i:num))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (i:num))
            ((real_pow:real->num->real) (y:real)
            ((SUC:num->num) (n:num) - (i:num))))))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((binom:num#num->num)
                               ((n:num),(SUC:num->num) (n:num))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)))
      ((real_pow:real->num->real) (y:real)
      ((SUC:num->num) (n:num) - (SUC:num->num) (n:num)))))) [10] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [SUM_CLAUSES_LEFT;
  LE_0;
  BINOM_LT;
  LT;
  REAL_MUL_LID;
  SUB_0;
  real_pow;
  binom;
  REAL_MUL_LZERO;
  REAL_ADD_RID]),5,9;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((n:num) + 1))
      ((sum:(num->bool)->(num->real)->real) (0 + 1..(n:num) + 1)
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (i:num))
           ((real_pow:real->num->real) (y:real)
           (((n:num) + 1) - (i:num)))))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0]),5,10;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((SUC:num->num) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(SUC:num->num) (i:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [ADD1;
  SYM (REWRITE_CONV [SUM_OFFSET] (parse_term "sum(m+1..n+1) (\\i. f i)"))]),5,11;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((SUC:num->num) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(SUC:num->num) (i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM real_pow]),5,12;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))) /\
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((SUC:num->num) (n:num)))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(SUC:num->num) (i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,7,13;
      (real_add:real->real->real)
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real) (y:real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num))))))) =
      (real_add:real->real->real)
      ((real_pow:real->num->real) (y:real) ((SUC:num->num) (n:num)))
      ((real_add:real->real->real)
       ((sum:(num->bool)->(num->real)->real) (0..(n:num))
       (\(i:num).
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(SUC:num->num) (i:num))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (i:num)))
            ((real_pow:real->num->real) (y:real)
            ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num))))))) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a:real = e /\\ b = c + d ==> a + b = c + d + e"))),5,14;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real)
           ((real_add:real->real->real) (x:real) (y:real))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (y:real)
      ((SUC:num->num) (n:num) - 0))))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(SUC:num->num) (i:num))))
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(i:num)))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG; REAL_MUL_LID; SUB_0]),5,15;
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(x':num).
           (real_mul:real->real->real)
           ((real_add:real->real->real) (x:real) (y:real))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(x':num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (x':num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (x':num)))))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (y:real)
      ((SUC:num->num) (n:num) - 0))))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(SUC:num->num) (i:num)) +
                                    (binom:num#num->num)
                                    ((n:num),(i:num))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (i:num)))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (SUC:num->num) (i:num)))))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),5,16;
      (real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) (y:real))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(k:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (k:num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))))) =
      (real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((binom:num#num->num) ((n:num) + 1,0)))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
      ((real_pow:real->num->real) (y:real) (((n:num) + 1) - 0))))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num) + 1,(i:num) + 1)))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) ((i:num) + 1))
           ((real_pow:real->num->real) (y:real)
           (((n:num) + 1) - ((i:num) + 1)))))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow; binom; GSYM ADD1; GSYM SUM_LMUL]),5,17;
      (real_mul:real->real->real)
      ((real_add:real->real->real) (x:real) (y:real))
      ((sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(k:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (k:num))
           ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))))) =
      (sum:(num->bool)->(num->real)->real) (0..(SUC:num->num) (n:num))
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((SUC:num->num) (n:num),(k:num))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) (k:num))
           ((real_pow:real->num->real) (y:real)
           ((SUC:num->num) (n:num) - (k:num))))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [SUM_CLAUSES_LEFT; ADD1; ARITH_RULE (parse_term "0 <= n + 1"); SUM_OFFSET]),5,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow]),5,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More direct stepping theorems over the reals.                             *)
(* ------------------------------------------------------------------------- *)

let BINOM_TOP_STEP_REAL = Miz3_inline.prove
 (`!n k. &(binom(n + 1,k)):real =
           if k = n + 1 then &1
           else (&n + &1) / (&n + &1 - &k) * &(binom(n,k))`,
  ("@binding:Library/binomial.ml:194:4:BINOM_TOP_STEP_REAL:0", {miz|!(n:num) (k:num).
    (real_of_num:num->real)((binom:num#num->num) ((n:num) + 1,(k:num))) =
    (if (k:num) = (n:num) + 1
     then (real_of_num:num->real)1
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(k:num)))))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num))))) [1]
proof
  let n k be num;
  (k:num) = (n:num) + 1
  ==> (real_of_num:num->real)((binom:num#num->num)
                             ((n:num) + 1,(k:num))) =
      (real_of_num:num->real)1 [2]
  proof
    assume (k:num) = (n:num) + 1 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [BINOM_REFL]),3;
  ~((k:num) = (n:num) + 1)
  ==> (real_of_num:num->real)((binom:num#num->num)
                             ((n:num) + 1,(k:num))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(k:num)))))
      ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [4]
  proof
    assume ~((k:num) = (n:num) + 1) [5];
    (n:num) + 1 < (k:num)
    ==> (n:num) < (k:num)
    ==> (real_of_num:num->real)((binom:num#num->num)
                               ((n:num) + 1,(k:num))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(k:num)))))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num)))) [6]
    proof
      assume (n:num) + 1 < (k:num) [7];
      assume (n:num) < (k:num) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; REAL_MUL_RZERO]),8,7;
    (k:num) <= (n:num) + 1
    ==> (k:num) <= (n:num)
    ==> (real_of_num:num->real)((binom:num#num->num)
                               ((n:num) + 1,(k:num))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)(k:num)))))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num)))) [9]
    proof
      assume (k:num) <= (n:num) + 1 [10];
      assume (k:num) <= (n:num) [11];
      (real_le:real->real->bool) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)(n:num))
      ==> (real_mul:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(k:num)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num) + 1,(k:num)))) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num))))
      ==> (real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) + 1,(k:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(k:num)))))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num)))) [12]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_FIELD),10;
      (k:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)(k:num)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num) + 1,(k:num)))) =
          (real_mul:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num))))
      ==> (real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) + 1,(k:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(k:num)))))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num)))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),10,12;
      (real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_of_num:num->real)(k:num)))
      ((real_of_num:num->real)((binom:num#num->num)
                              ((n:num) + 1,(k:num)))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))))
      ==> (real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) + 1,(k:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(k:num)))))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num)))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "k <= n:num")),11,10,13;
      (((n:num) + 1) - (k:num)) *
      (binom:num#num->num) ((n:num) + 1,(k:num)) =
      ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num))
      ==> (real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) + 1,(k:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(k:num)))))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num)))) [15] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_EQ;
  GSYM REAL_OF_NUM_MUL;
  GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUB]),11,10,14;
      (real_of_num:num->real)((binom:num#num->num)
                             ((n:num) + 1,(k:num))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(k:num)))))
      ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "k:num"] BINOM_TOP_STEP)),11,10,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [BINOM_LT; REAL_MUL_RZERO]),11,10,16;
    (real_of_num:num->real)((binom:num#num->num) ((n:num) + 1,(k:num))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_sub:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(k:num)))))
    ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [17]
      by MIZ3_HOL_BRANCHES [""] 2 (FIRST_X_ASSUM
  ((o) STRIP_ASSUME_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "~(k = n + 1) ==> n < k /\\ n + 1 < k \\/ k <= n /\\ k <= n + 1"))))),5,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BINOM_REFL]),5,17;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
|miz}));;

let BINOM_BOTTOM_STEP_REAL = Miz3_inline.prove
 (`!n k. &(binom(n,k+1)):real = (&n - &k) / (&k + &1) * &(binom(n,k))`,
  ("@binding:Library/binomial.ml:208:4:BINOM_BOTTOM_STEP_REAL:0", {miz|!(n:num) (k:num).
    (real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num) + 1)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)(k:num)))
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1)))
    ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [1]
proof
  let n k be num;
  (n:num) < (k:num)
  ==> (real_of_num:num->real)((binom:num#num->num)
                             ((n:num),(k:num) + 1)) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)(k:num)))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [2]
  proof
    assume (n:num) < (k:num) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [BINOM_LT; ARITH_RULE (parse_term "n < k ==> n < k + 1"); REAL_MUL_RZERO]),3;
  (k:num) <= (n:num)
  ==> (real_of_num:num->real)((binom:num#num->num)
                             ((n:num),(k:num) + 1)) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)(k:num)))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num)))) [4]
  proof
    assume (k:num) <= (n:num) [5];
    (real_mul:real->real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1))
    ((real_of_num:num->real)((binom:num#num->num)
                            ((n:num),(k:num) + 1))) =
    (real_mul:real->real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)(k:num)))
    ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))))
    ==> (real_of_num:num->real)((binom:num#num->num)
                               ((n:num),(k:num) + 1)) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)(k:num)))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num)))) [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_FIELD),5;
    ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
    ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num))
    ==> (real_of_num:num->real)((binom:num#num->num)
                               ((n:num),(k:num) + 1)) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)(k:num)))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num)))) [7] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_EQ;
  GSYM REAL_OF_NUM_MUL;
  GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUB]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "k:num"] BINOM_BOTTOM_STEP)),5,7;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "n:num < k \\/ k <= n"))),2,4;
|miz}));;

let REAL_OF_NUM_BINOM = Miz3_inline.prove
 (`!n k. &(binom(n,k)):real =
             if k <= n then &(FACT n) / (&(FACT(n - k)) * &(FACT k))
             else &0`,
  ("@binding:Library/binomial.ml:217:4:REAL_OF_NUM_BINOM:0", {miz|!(n:num) (k:num).
    (real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))) =
    (if (k:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0) [1]
proof
  let n k be num;
  (k:num) <= (n:num)
  ==> (real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))) =
      (real_div:real->real->real)
      ((real_of_num:num->real)((FACT:num->num) (n:num)))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
      ((real_of_num:num->real)((FACT:num->num) (k:num)))) [2]
  proof
    assume (k:num) <= (n:num) [3];
    !(d:num).
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((k:num) + (d:num),(k:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num)
                                 (((k:num) + (d:num)) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num)))) =
        (real_of_num:num->real)((FACT:num->num) ((k:num) + (d:num))) [4]
    proof
      let d be num;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((binom:num#num->num)
                              ((d:num) + (k:num),(k:num))))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((FACT:num->num) (d:num)))
      ((real_of_num:num->real)((FACT:num->num) (k:num)))) =
      (real_of_num:num->real)((FACT:num->num) (d:num) *
                              (FACT:num->num) (k:num) *
                              (binom:num#num->num)
                              ((d:num) + (k:num),(k:num))) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_OF_NUM_MUL; MULT_AC]),3;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((binom:num#num->num)
                              ((d:num) + (k:num),(k:num))))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((FACT:num->num) (d:num)))
      ((real_of_num:num->real)((FACT:num->num) (k:num)))) =
      (real_of_num:num->real)((FACT:num->num) ((d:num) + (k:num))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM BINOM_FACT]),3,5;
      (real_mul:real->real->real)
      ((real_of_num:num->real)((binom:num#num->num)
                              ((k:num) + (d:num),(k:num))))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((FACT:num->num) (d:num)))
      ((real_of_num:num->real)((FACT:num->num) (k:num)))) =
      (real_of_num:num->real)((FACT:num->num) ((k:num) + (d:num))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_SUB2]),3,7;
    (real_mul:real->real->real)
    ((real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
    ((real_of_num:num->real)((FACT:num->num) (k:num)))) =
    (real_of_num:num->real)((FACT:num->num) (n:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS]))),3,4;
    (real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
    ((real_of_num:num->real)((FACT:num->num) (k:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_EQ_RDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; FACT_LT]),3,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [BINOM_LT; GSYM NOT_LE]),3,9;
  ~((k:num) <= (n:num))
  ==> (real_of_num:num->real)((binom:num#num->num) ((n:num),(k:num))) =
      (real_of_num:num->real)0 [10]
  proof
    assume ~((k:num) <= (n:num)) [11];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [BINOM_LT; GSYM NOT_LE]),11;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some additional theorems for stepping both arguments together.            *)
(* ------------------------------------------------------------------------- *)

let BINOM_BOTH_STEP_REAL = Miz3_inline.prove
 (`!p k. &(binom(p + 1,k + 1)):real = (&p + &1) / (&k + &1) * &(binom(p,k))`,
  ("@binding:Library/binomial.ml:232:4:BINOM_BOTH_STEP_REAL:0", {miz|!(p:num) (k:num).
    (real_of_num:num->real)((binom:num#num->num)
                           ((p:num) + 1,(k:num) + 1)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1)))
    ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [1]
proof
  !(p:num) (k:num).
      (if (k:num) + 1 = (p:num) + 1
       then (real_of_num:num->real)1
       else (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)1))
            ((real_add:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)((k:num) + 1)))))
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(k:num)))
             ((real_add:real->real->real)
              ((real_of_num:num->real)(k:num))
             ((real_of_num:num->real)1)))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((p:num),(k:num)))))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [2]
  proof
    let p k be num;
    (k:num) = (p:num)
    ==> (real_of_num:num->real)1 =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num)))) [3]
    proof
      assume (k:num) = (p:num) [4];
      (real_of_num:num->real)(k:num) = (real_of_num:num->real)(p:num)
      ==> (real_of_num:num->real)1 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)1) [5] by CONV_TAC REAL_FIELD;
      (k:num) = (p:num)
      ==> (real_of_num:num->real)1 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)1) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_EQ]),5;
      (real_of_num:num->real)1 =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)1) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BINOM_REFL]),4,7;
    ~((k:num) = (p:num))
    ==> (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)((k:num) + 1)))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(k:num)))
         ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
         ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num)))) [8]
    proof
      assume ~((k:num) = (p:num)) [9];
      ~((real_of_num:num->real)(k:num) =
        (real_of_num:num->real)(p:num))
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))) [10]
        by CONV_TAC REAL_FIELD;
      ~((k:num) = (p:num))
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_EQ]),10;
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)((k:num) + 1)))))
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(k:num)))
       ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
       ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num))))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BINOM_REFL]),9,12;
    (if (k:num) = (p:num)
     then (real_of_num:num->real)1
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1)))
    ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [13]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQ_ADD_RCANCEL]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BINOM_TOP_STEP_REAL; BINOM_BOTTOM_STEP_REAL]),2;
|miz}));;

let BINOM_BOTH_STEP = Miz3_inline.prove
 (`!p k. (k + 1) * binom(p + 1,k + 1) = (p + 1) * binom(p,k)`,
  ("@binding:Library/binomial.ml:240:4:BINOM_BOTH_STEP:0", {miz|!(p:num) (k:num).
    ((k:num) + 1) * (binom:num#num->num) ((p:num) + 1,(k:num) + 1) =
    ((p:num) + 1) * (binom:num#num->num) ((p:num),(k:num)) [1]
proof
  !(p:num) (k:num).
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1))
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
       ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num))))) =
      (real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_of_num:num->real)1))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [2]
    by CONV_TAC REAL_FIELD;
  !(p:num) (k:num).
      (real_mul:real->real->real)
      ((real_of_num:num->real)((k:num) + 1))
      ((real_of_num:num->real)((binom:num#num->num)
                              ((p:num) + 1,(k:num) + 1))) =
      (real_mul:real->real->real)
      ((real_of_num:num->real)((p:num) + 1))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BINOM_BOTH_STEP_REAL; GSYM REAL_OF_NUM_ADD]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL]),3;
|miz}));;

let BINOM_BOTH_STEP_DOWN = Miz3_inline.prove
 (`!p k. (k = 0 ==> p = 0) ==> k * binom(p,k) = p * binom(p - 1,k - 1)`,
  ("@binding:Library/binomial.ml:246:4:BINOM_BOTH_STEP_DOWN:0", {miz|!(p:num) (k:num).
    ((k:num) = 0 ==> (p:num) = 0)
    ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
        (p:num) * (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [1]
proof
  (0 = 0 ==> 0 = 0)
  ==> 0 * (binom:num#num->num) (0,0) =
      0 * (binom:num#num->num) (0 - 1,0 - 1) [2]
    by SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH];
  !(k:num).
      (((k:num) = 0 ==> 0 = 0)
       ==> (k:num) * (binom:num#num->num) (0,(k:num)) =
           0 * (binom:num#num->num) (0 - 1,(k:num) - 1))
      ==> ((SUC:num->num) (k:num) = 0 ==> 0 = 0)
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num) (0,(SUC:num->num) (k:num)) =
          0 * (binom:num#num->num) (0 - 1,(SUC:num->num) (k:num) - 1) [3]
  proof
    let k be num;
    assume ((k:num) = 0 ==> 0 = 0)
           ==> (k:num) * (binom:num#num->num) (0,(k:num)) =
               0 * (binom:num#num->num) (0 - 1,(k:num) - 1) [4];
    ((k:num) + 1) * 0 = 0 * (binom:num#num->num) (0,(k:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES]),4;
    (SUC:num->num) (k:num) * 0 =
    0 * (binom:num#num->num) (0,(SUC:num->num) (k:num) - 1) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUC_SUB1; ADD1; BINOM_BOTH_STEP]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),4,6;
  !(p:num).
      (!(k:num).
           ((k:num) = 0 ==> (p:num) = 0)
           ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
               (p:num) * (binom:num#num->num) ((p:num) - 1,(k:num) - 1))
      ==> (0 = 0 ==> (SUC:num->num) (p:num) = 0)
      ==> 0 * (binom:num#num->num) ((SUC:num->num) (p:num),0) =
          (SUC:num->num) (p:num) *
          (binom:num#num->num) ((SUC:num->num) (p:num) - 1,0 - 1) [7]
  proof
    let p be num;
    assume !(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [8];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),8;
  !(p:num) (k:num).
      (((k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
       ==> (k:num) *
           (binom:num#num->num) ((SUC:num->num) (p:num),(k:num)) =
           (SUC:num->num) (p:num) *
           (binom:num#num->num)
           ((SUC:num->num) (p:num) - 1,(k:num) - 1))
      ==> (!(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1))
      ==> ((SUC:num->num) (k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) (p:num),(SUC:num->num) (k:num)) =
          (SUC:num->num) (p:num) *
          (binom:num#num->num)
          ((SUC:num->num) (p:num) - 1,(SUC:num->num) (k:num) - 1) [9]
  proof
    let p k be num;
    assume ((k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
           ==> (k:num) *
               (binom:num#num->num) ((SUC:num->num) (p:num),(k:num)) =
               (SUC:num->num) (p:num) *
               (binom:num#num->num)
               ((SUC:num->num) (p:num) - 1,(k:num) - 1) [10];
    assume !(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [11];
    ((SUC:num->num) (k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
    ==> (SUC:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) (p:num),(SUC:num->num) (k:num)) =
        (SUC:num->num) (p:num) *
        (binom:num#num->num)
        ((SUC:num->num) (p:num) - 1,(SUC:num->num) (k:num) - 1) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUC_SUB1; ADD1; BINOM_BOTH_STEP]),11,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),11,10,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,7,9;
|miz}));;

let BINOM = Miz3_inline.prove
 (`!n k. binom(n,k) =
            if k <= n then FACT(n) DIV (FACT(n - k) * FACT(k))
            else 0`,
  ("@binding:Library/binomial.ml:253:4:BINOM:0", {miz|!(n:num) (k:num).
    (binom:num#num->num) ((n:num),(k:num)) =
    (if (k:num) <= (n:num)
     then (FACT:num->num) (n:num) DIV
          ((FACT:num->num) ((n:num) - (k:num)) *
           (FACT:num->num) (k:num))
     else 0) [1]
proof
  let n k be num;
  (k:num) <= (n:num)
  ==> (binom:num#num->num) ((n:num),(k:num)) =
      (FACT:num->num) (n:num) DIV
      ((FACT:num->num) ((n:num) - (k:num)) * (FACT:num->num) (k:num)) [2]
  proof
    assume (k:num) <= (n:num) [3];
    !(d:num).
        (FACT:num->num) ((k:num) + (d:num)) =
        (binom:num#num->num) ((k:num) + (d:num),(k:num)) *
        (FACT:num->num) (((k:num) + (d:num)) - (k:num)) *
        (FACT:num->num) (k:num) [4]
    proof
      let d be num;
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) *
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) [5] by REWRITE_TAC [MULT_AC];
      (FACT:num->num) ((d:num) + (k:num)) =
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) *
      (FACT:num->num) (((d:num) + (k:num)) - (k:num)) *
      (FACT:num->num) (k:num) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM BINOM_FACT; ADD_SUB]),5;
    qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ADD_SYM]),6;
    (FACT:num->num) (n:num) =
    (binom:num#num->num) ((n:num),(k:num)) *
    (FACT:num->num) ((n:num) - (k:num)) *
    (FACT:num->num) (k:num) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS]))),3,4;
    (FACT:num->num) (n:num) =
    (binom:num#num->num) ((n:num),(k:num)) *
    (FACT:num->num) ((n:num) - (k:num)) *
    (FACT:num->num) (k:num) +
    0 /\
    0 < (FACT:num->num) ((n:num) - (k:num)) * (FACT:num->num) (k:num) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LT_MULT; FACT_LT; ADD_CLAUSES]),3,7;
    ?(r:num).
        (FACT:num->num) (n:num) =
        (binom:num#num->num) ((n:num),(k:num)) *
        (FACT:num->num) ((n:num) - (k:num)) *
        (FACT:num->num) (k:num) +
        (r:num) /\
        (r:num) <
        (FACT:num->num) ((n:num) - (k:num)) * (FACT:num->num) (k:num) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),3,8;
    (FACT:num->num) (n:num) DIV
    ((FACT:num->num) ((n:num) - (k:num)) * (FACT:num->num) (k:num)) =
    (binom:num#num->num) ((n:num),(k:num)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DIV_UNIQ),3,9;
    (binom:num#num->num) ((n:num),(k:num)) =
    (FACT:num->num) (n:num) DIV
    ((FACT:num->num) ((n:num) - (k:num)) * (FACT:num->num) (k:num)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),3,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [BINOM_EQ_0; GSYM NOT_LE]),3,11;
  ~((k:num) <= (n:num)) ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [12]
  proof
    assume ~((k:num) <= (n:num)) [13];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [BINOM_EQ_0; GSYM NOT_LE]),13;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,12;
|miz}));;

let DIVIDES_GCD_BINOM = Miz3_inline.prove
 (`!n k. n divides gcd(n,k) * binom(n,k)`,
  ("@binding:Library/binomial.ml:265:4:DIVIDES_GCD_BINOM:0", {miz|!(n:num) (k:num).
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),(k:num)) *
     (binom:num#num->num) ((n:num),(k:num))) [1]
proof
  let n k be num;
  (k:num) = 0
  ==> (num_divides:num->num->bool) (n:num)
      ((num_gcd:num#num->num) ((n:num),(k:num)) *
       (binom:num#num->num) ((n:num),(k:num))) [2]
  proof
    assume (k:num) = 0 [3];
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),0) *
     (binom:num#num->num) ((n:num),0)) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((k:num) = 0)
  ==> (num_divides:num->num->bool) (n:num)
      ((num_gcd:num#num->num) ((n:num),(k:num)) *
       (binom:num#num->num) ((n:num),(k:num))) [5]
  proof
    assume ~((k:num) = 0) [6];
    ~((k:num) = 0)
    ==> (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
        (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1)
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [7]
      by CONV_TAC NUMBER_RULE;
    (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
    (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1)
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,7;
    (((k:num) = 0 ==> (n:num) = 0)
     ==> (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
         (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1))
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,8;
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),(k:num)) *
     (binom:num#num->num) ((n:num),(k:num))) [10] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o)
        ((o)
           ((o) MP_TAC
              (PART_MATCH ((o) ((o) rand lhand) rand) BINOM_BOTH_STEP_DOWN))
           rand) rand) snd)),6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,10;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,5;
|miz}));;

let DIVIDES_COPRIME_BINOM = Miz3_inline.prove
 (`!n k. coprime(n,k) ==> n divides binom (n,k)`,
  ("@binding:Library/binomial.ml:273:4:DIVIDES_COPRIME_BINOM:0", {miz|!(n:num) (k:num).
    (num_coprime:num#num->bool) ((n:num),(k:num))
    ==> (num_divides:num->num->bool) (n:num)
        ((binom:num#num->num) ((n:num),(k:num))) [1] by MESON_TAC
  [DIVIDES_GCD_BINOM;
  MULT_CLAUSES;
  NUMBER_RULE (parse_term "coprime(n,k) <=> gcd(n,k) = 1")];
|miz}));;

let DIVIDES_PRIME_BINOM = Miz3_inline.prove
 (`!n p. prime p /\ 0 < n /\ n < p ==> p divides binom(p,n)`,
  ("@binding:Library/binomial.ml:278:4:DIVIDES_PRIME_BINOM:0", {miz|!(n:num) (p:num).
    (prime:num->bool) (p:num) /\ 0 < (n:num) /\ (n:num) < (p:num)
    ==> (num_divides:num->num->bool) (p:num)
        ((binom:num#num->num) ((p:num),(n:num))) [1]
proof
  !(p:num) (n:num).
      (n:num) < (p:num)
      ==> 0 < (n:num)
      ==> (prime:num->bool) (p:num)
      ==> (num_divides:num->num->bool) (p:num)
          ((binom:num#num->num) ((p:num),(n:num))) [2]
  proof
    let p n be num;
    assume (n:num) < (p:num) [3];
    assume 0 < (n:num) [4];
    assume (prime:num->bool) (p:num) [5];
    (num_divides:num->num->bool) (p:num) (n:num)
    ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [6]
    proof
      assume (num_divides:num->num->bool) (p:num) (n:num) [7];
      (p:num) <= (n:num) \/ (n:num) = 0
      ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),5,4,3,7,8;
    ~(num_divides:num->num->bool) (p:num) (n:num)
    ==> (num_coprime:num#num->bool) ((p:num),(n:num)) [9]
    proof
      assume ~(num_divides:num->num->bool) (p:num) (n:num) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PRIME_COPRIME_EQ_NONDIVISIBLE]),5,4,3,10;
    (num_coprime:num#num->bool) ((p:num),(n:num)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:num) divides n")),5,4,3,6,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_COPRIME_BINOM),5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Additional lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let BINOM_SYM = Miz3_inline.prove
 (`!n k. binom(n,n-k) = if k <= n then binom(n,k) else 1`,
  ("@binding:Library/binomial.ml:289:4:BINOM_SYM:0", {miz|!(n:num) (k:num).
    (binom:num#num->num) ((n:num),(n:num) - (k:num)) =
    (if (k:num) <= (n:num)
     then (binom:num#num->num) ((n:num),(k:num))
     else 1) [1]
proof
  let n k be num;
  (k:num) <= (n:num)
  ==> (binom:num#num->num) ((n:num),(n:num) - (k:num)) =
      (binom:num#num->num) ((n:num),(k:num)) [2]
  proof
    assume (k:num) <= (n:num) [3];
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) (k:num)))
    ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
    ((real_of_num:num->real)((FACT:num->num) (k:num)))) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_OF_NUM_MUL; MULT_SYM]),3;
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num)
                             ((n:num) - ((n:num) - (k:num)))))
    ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))) =
    (real_div:real->real->real)
    ((real_of_num:num->real)((FACT:num->num) (n:num)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
    ((real_of_num:num->real)((FACT:num->num) (k:num)))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "k:num <= n ==> n - (n - k) = k")]),3,4;
    (if (n:num) - (k:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - ((n:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num)))))
     else (real_of_num:num->real)0) =
    (if (k:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n - k:num <= n")]),3,5;
    (binom:num#num->num) ((n:num),(n:num) - (k:num)) =
    (binom:num#num->num) ((n:num),(k:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ; REAL_OF_NUM_BINOM]),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [binom; ARITH_RULE (parse_term "~(k <= n) ==> n - k = 0")]),3,7;
  ~((k:num) <= (n:num))
  ==> (binom:num#num->num) ((n:num),(n:num) - (k:num)) = 1 [8]
  proof
    assume ~((k:num) <= (n:num)) [9];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [binom; ARITH_RULE (parse_term "~(k <= n) ==> n - k = 0")]),9;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,8;
|miz}));;

let BINOM_MUL_SHIFT = Miz3_inline.prove
 (`!m n k. k <= m
           ==> binom(n,m) * binom(m,k) = binom(n,k) * binom(n - k,m - k)`,
  ("@binding:Library/binomial.ml:298:4:BINOM_MUL_SHIFT:0", {miz|!(m:num) (n:num) (k:num).
    (k:num) <= (m:num)
    ==> (binom:num#num->num) ((n:num),(m:num)) *
        (binom:num#num->num) ((m:num),(k:num)) =
        (binom:num#num->num) ((n:num),(k:num)) *
        (binom:num#num->num) ((n:num) - (k:num),(m:num) - (k:num)) [1]
proof
  !(n:num) (m:num) (k:num).
      (k:num) <= (m:num)
      ==> (binom:num#num->num) ((n:num),(m:num)) *
          (binom:num#num->num) ((m:num),(k:num)) =
          (binom:num#num->num) ((n:num),(k:num)) *
          (binom:num#num->num) ((n:num) - (k:num),(m:num) - (k:num)) [2]
  proof
    let n m k be num;
    assume (k:num) <= (m:num) [3];
    (n:num) < (m:num)
    ==> (real_mul:real->real->real)
        (if (m:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (m:num))))
              ((real_of_num:num->real)((FACT:num->num) (m:num))))
         else (real_of_num:num->real)0)
        (if (k:num) <= (m:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (m:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((m:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0) =
        (real_mul:real->real->real)
        (if (k:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0)
        (if (m:num) - (k:num) <= (n:num) - (k:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num)
                                      ((n:num) - (k:num))))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) -
                                        (k:num) -
                                        ((m:num) - (k:num)))))
              ((real_of_num:num->real)((FACT:num->num)
                                      ((m:num) - (k:num)))))
         else (real_of_num:num->real)0) [4]
    proof
      assume (n:num) < (m:num) [5];
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [6]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [7];
        assume (k:num) <= (n:num) [8];
        assume (m:num) <= (n:num) [9];
        (F:bool) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,9,8,7,10;
      ~((m:num) - (k:num) <= (n:num) - (k:num))
      ==> (k:num) <= (n:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_of_num:num->real)0 [11]
      proof
        assume ~((m:num) - (k:num) <= (n:num) - (k:num)) [12];
        assume (k:num) <= (n:num) [13];
        assume (m:num) <= (n:num) [14];
        (F:bool) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,14,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,14,13,12,15;
      ~((k:num) <= (n:num))
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_of_num:num->real)0 [16]
      proof
        assume ~((k:num) <= (n:num)) [17];
        assume (m:num) <= (n:num) [18];
        (F:bool) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),3,5,18,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,18,17,19;
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> ~((m:num) <= (n:num))
      ==> (real_of_num:num->real)0 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [20]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [21];
        assume (k:num) <= (n:num) [22];
        assume ~((m:num) <= (n:num)) [23];
        (F:bool) [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,23,22,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,23,22,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT
  (then_ COND_CASES_TAC (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]))),3,5,6,11,16,20;
    ~((n:num) < (m:num))
    ==> (real_mul:real->real->real)
        (if (m:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (m:num))))
              ((real_of_num:num->real)((FACT:num->num) (m:num))))
         else (real_of_num:num->real)0)
        (if (k:num) <= (m:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (m:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((m:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0) =
        (real_mul:real->real->real)
        (if (k:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0)
        (if (m:num) - (k:num) <= (n:num) - (k:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num)
                                      ((n:num) - (k:num))))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) -
                                        (k:num) -
                                        ((m:num) - (k:num)))))
              ((real_of_num:num->real)((FACT:num->num)
                                      ((m:num) - (k:num)))))
         else (real_of_num:num->real)0) [25]
    proof
      assume ~((n:num) < (m:num)) [26];
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> (k:num) <= (m:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [27]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [28];
        assume (k:num) <= (n:num) [29];
        assume (k:num) <= (m:num) [30];
        assume (m:num) <= (n:num) [31];
        ~((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))) =
          (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (m:num)) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (n:num)) =
              (real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num) (m:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (m:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((m:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((m:num) - (k:num)))))) [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),30,31,31,30,29,28;
        ~((FACT:num->num) ((m:num) - (k:num)) = 0)
        ==> ~((FACT:num->num) ((n:num) - (k:num)) = 0)
        ==> ~((FACT:num->num) ((n:num) - (m:num)) = 0)
        ==> ~((FACT:num->num) (m:num) = 0)
        ==> ~((FACT:num->num) (n:num) = 0)
        ==> (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num) (m:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (m:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((m:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((m:num) - (k:num)))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ]),30,31,31,30,29,28,32;
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) (m:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ((o) MP_TAC (C SPEC FACT_NZ))
  [parse_term "n:num";
  parse_term "m:num";
  parse_term "n - m:num";
  parse_term "n - k:num";
  parse_term "m - k:num"]),30,31,31,30,29,28,33;
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) (m:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num)
                                 ((n:num) -
                                  (k:num) -
                                  ((m:num) - (k:num)))))
        ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term "k:num <= m /\\ m <= n ==> n - k - (m - k) = n - m")]),30,31,31,30,29,28,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),30,26,31,30,29,28,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT
  (thenl_ COND_CASES_TAC
     [ALL_TAC;
     then_ (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))) ASM_ARITH_TAC])),3,26,27;
    (real_mul:real->real->real)
    (if (m:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num))))
     else (real_of_num:num->real)0)
    (if (k:num) <= (m:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0) =
    (real_mul:real->real->real)
    (if (k:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0)
    (if (m:num) - (k:num) <= (n:num) - (k:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))
     else (real_of_num:num->real)0) [36]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n:num < m")),3,4,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL; REAL_OF_NUM_BINOM]),3,36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let APPELL_SEQUENCE = Miz3_inline.prove
 (`!c n x y. sum (0..n)
               (\k.  &(binom(n,k)) *
                     sum(0..k)
                        (\l. &(binom(k,l)) * c l * x pow (k - l)) *
                     y pow (n - k)) =
           sum (0..n) (\k. &(binom(n,k)) * c k * (x + y) pow (n - k))`,
  ("@binding:Library/binomial.ml:316:4:APPELL_SEQUENCE:0", {miz|!(c:num->real) (n:num) (x:real) (y:real).
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real)
          ((sum:(num->bool)->(num->real)->real) (0..(k:num))
          (\(l:num).
               (real_mul:real->real->real)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((k:num),(l:num))))
               ((real_mul:real->real->real) ((c:num->real) (l:num))
               ((real_pow:real->num->real) (x:real)
               ((k:num) - (l:num))))))
         ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) =
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real) ((c:num->real) (k:num))
         ((real_pow:real->num->real)
          ((real_add:real->real->real) (x:real) (y:real))
         ((n:num) - (k:num))))) [1]
proof
  !(c:num->real) (x:real) (y:real) (n:num).
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(k:num))))
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (0..(k:num))
            (\(l:num).
                 (real_mul:real->real->real)
                 ((real_of_num:num->real)((binom:num#num->num)
                                         ((k:num),(l:num))))
                 ((real_mul:real->real->real) ((c:num->real) (l:num))
                 ((real_pow:real->num->real) (x:real)
                 ((k:num) - (l:num))))))
           ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) =
      (sum:(num->bool)->(num->real)->real) (0..(n:num))
      (\(k:num).
           (real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num),(k:num))))
           ((real_mul:real->real->real) ((c:num->real) (k:num))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) (x:real) (y:real))
           ((n:num) - (k:num))))) [2]
  proof
    let c be num->real;
    let x y be real;
    let n be num;
    !(k:num) (j:num).
        (0 <= (k:num) /\ (k:num) <= (n:num)) /\
        0 <= (j:num) /\
        (j:num) <= (n:num) - (k:num)
        ==> ((0 <= (k:num) + (j:num) /\ (k:num) + (j:num) <= (n:num)) /\
             0 <= (k:num) /\
             (k:num) <= (k:num) + (j:num)) /\
            ((k:num) + (j:num)) - (k:num) = (j:num) [3] by ARITH_TAC;
    !(j:num) (k:num).
        (0 <= (k:num) /\ (k:num) <= (n:num)) /\
        0 <= (j:num) /\
        (j:num) <= (k:num)
        ==> ((0 <= (j:num) /\ (j:num) <= (n:num)) /\
             0 <= (k:num) - (j:num) /\
             (k:num) - (j:num) <= (n:num) - (j:num)) /\
            (j:num) + (k:num) - (j:num) = (k:num) /\
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(j:num))))
            ((real_mul:real->real->real) ((c:num->real) (j:num))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num) - (j:num),
                                      (k:num) - (j:num))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
            ((real_pow:real->num->real) (y:real)
            ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(k:num))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((k:num),(j:num))))
             ((real_mul:real->real->real) ((c:num->real) (j:num))
             ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
            ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))) [4]
    proof
      let j k be num;
      (j:num) <= (k:num)
      ==> 0 <= (j:num)
      ==> (k:num) <= (n:num)
      ==> 0 <= (k:num)
      ==> ((0 <= (j:num) /\ (j:num) <= (n:num)) /\
           0 <= (k:num) - (j:num) /\
           (k:num) - (j:num) <= (n:num) - (j:num)) /\
          (j:num) + (k:num) - (j:num) = (k:num) /\
          (real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(j:num))))
          ((real_mul:real->real->real) ((c:num->real) (j:num))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((n:num) - (j:num),
                                    (k:num) - (j:num))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
          ((real_pow:real->num->real) (y:real)
          ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
          (real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num),(k:num))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((k:num),(j:num))))
           ((real_mul:real->real->real) ((c:num->real) (j:num))
           ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
          ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))) [5]
      proof
        assume (j:num) <= (k:num) [6];
        assume 0 <= (j:num) [7];
        assume (k:num) <= (n:num) [8];
        assume 0 <= (k:num) [9];
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num))))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((k:num),(j:num)))) =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(j:num))))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num) - (j:num),(k:num) - (j:num)))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_EQ; BINOM_MUL_SHIFT]),9,8,7,6;
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(j:num))))
        ((real_mul:real->real->real) ((c:num->real) (j:num))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) - (j:num),(k:num) - (j:num))))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
        ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))))) =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((k:num),(j:num))))
         ((real_mul:real->real->real) ((c:num->real) (j:num))
         ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
        ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_RING
     (parse_term
        "c * d:real = a * b ==> a * z * b * x * y = c * (d * z * x) * y"))),9,8,7,6,10;
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(j:num))))
        ((real_mul:real->real->real) ((c:num->real) (j:num))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num) - (j:num),(k:num) - (j:num))))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
        ((real_pow:real->num->real) (y:real)
        ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
        (real_mul:real->real->real)
        ((real_of_num:num->real)((binom:num#num->num)
                                ((n:num),(k:num))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((k:num),(j:num))))
         ((real_mul:real->real->real) ((c:num->real) (j:num))
         ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
        ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term "j:num <= k /\\ k <= n ==> (n - j) - (k - j) = n - k")]),9,8,7,6,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])),9,8,7,6,12;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
    !(k:num) (j:num).
        (0 <= (k:num) /\ (k:num) <= (n:num)) /\
        0 <= (j:num) /\
        (j:num) <= (k:num)
        ==> ((0 <= (j:num) /\ (j:num) <= (n:num)) /\
             0 <= (k:num) - (j:num) /\
             (k:num) - (j:num) <= (n:num) - (j:num)) /\
            (j:num) + (k:num) - (j:num) = (k:num) /\
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(j:num))))
            ((real_mul:real->real->real) ((c:num->real) (j:num))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num) - (j:num),
                                      (k:num) - (j:num))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
            ((real_pow:real->num->real) (y:real)
            ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
            (real_mul:real->real->real)
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((n:num),(k:num))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((k:num),(j:num))))
             ((real_mul:real->real->real) ((c:num->real) (j:num))
             ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
            ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
    (!(k:num) (j:num).
         (0 <= (k:num) /\ (k:num) <= (n:num)) /\
         0 <= (j:num) /\
         (j:num) <= (n:num) - (k:num)
         ==> ((0 <= (k:num) + (j:num) /\ (k:num) + (j:num) <= (n:num)) /\
              0 <= (k:num) /\
              (k:num) <= (k:num) + (j:num)) /\
             ((k:num) + (j:num)) - (k:num) = (j:num)) /\
    (!(k:num) (j:num).
         (0 <= (k:num) /\ (k:num) <= (n:num)) /\
         0 <= (j:num) /\
         (j:num) <= (k:num)
         ==> ((0 <= (j:num) /\ (j:num) <= (n:num)) /\
              0 <= (k:num) - (j:num) /\
              (k:num) - (j:num) <= (n:num) - (j:num)) /\
             (j:num) + (k:num) - (j:num) = (k:num) /\
             (real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num),(j:num))))
             ((real_mul:real->real->real) ((c:num->real) (j:num))
             ((real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((n:num) - (j:num),
                                       (k:num) - (j:num))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
             ((real_pow:real->num->real) (y:real)
             ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
             (real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num),(k:num))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((k:num),(j:num))))
              ((real_mul:real->real->real) ((c:num->real) (j:num))
              ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
             ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) [14]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,13;
    (!(k:num) (j:num).
         (k:num) IN 0..(n:num) /\ (j:num) IN 0..(n:num) - (k:num)
         ==> ((k:num) + (j:num) IN 0..(n:num) /\
              (k:num) IN 0..(k:num) + (j:num)) /\
             (k:num),((k:num) + (j:num)) - (k:num) = (k:num),(j:num)) /\
    (!(k:num) (j:num).
         (k:num) IN 0..(n:num) /\ (j:num) IN 0..(k:num)
         ==> ((j:num) IN 0..(n:num) /\
              (k:num) - (j:num) IN 0..(n:num) - (j:num)) /\
             (j:num) + (k:num) - (j:num),(j:num) = (k:num),(j:num) /\
             (real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num),(j:num))))
             ((real_mul:real->real->real) ((c:num->real) (j:num))
             ((real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((n:num) - (j:num),
                                       (k:num) - (j:num))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))
             ((real_pow:real->num->real) (y:real)
             ((n:num) - (j:num) - ((k:num) - (j:num))))))) =
             (real_mul:real->real->real)
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((n:num),(k:num))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((k:num),(j:num))))
              ((real_mul:real->real->real) ((c:num->real) (j:num))
              ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
             ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIR_EQ; IN_NUMSEG]),14;
    ((((/\) :bool->bool->bool)
    (((!) :(num#num->bool)->bool)
     (\(y :num#num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(k :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (k :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (n :num))))
                  ((((IN) :num->(num->bool)->bool) (j :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) (_0 :num)))
                    ((((-) :num->num->num) (n :num)) (k :num))))))
                ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :num#num->(num#num->bool)->bool)
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num)
                     ((((+) :num->num->num) (x :num)) (y :num)))
                    (x :num))))))))) (y :num#num)))
          ((GSPEC :(num#num->bool)->num#num->bool)
           (\(v :num#num).
            (((?) :(num->bool)->bool)
             (\(k :num).
              (((?) :(num->bool)->bool)
               (\(j :num).
                ((((SETSPEC :num#num->bool->num#num->bool)
                   (v :num#num))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (k :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num) (_0 :num))) (n :num))))
                   ((((IN) :num->(num->bool)->bool) (j :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                 ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
        ((((=) :num#num->num#num->bool)
          (((GABS :((num#num->num#num)->bool)->num#num->num#num)
            (\(f :num#num->num#num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num#num->num#num->bool)
                   ((f :num#num->num#num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num) (y :num))
                   ((((-) :num->num->num) (x :num)) (y :num))))))))))
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num)
                     ((((+) :num->num->num) (x :num)) (y :num)))
                    (x :num))))))))) (y :num#num)))) (y :num#num)))))))
    (((!) :(num#num->bool)->bool)
    (\(x' :num#num).
     ((((==>) :bool->bool->bool)
       ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
        ((GSPEC :(num#num->bool)->num#num->bool)
         (\(v :num#num).
          (((?) :(num->bool)->bool)
           (\(k :num).
            (((?) :(num->bool)->bool)
             (\(j :num).
              ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (k :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) (_0 :num))) (n :num))))
                 ((((IN) :num->(num->bool)->bool) (j :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (k :num)))))
               ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
      ((((/\) :bool->bool->bool)
        ((((IN) :num#num->(num#num->bool)->bool)
          (((GABS :((num#num->num#num)->bool)->num#num->num#num)
            (\(f :num#num->num#num).
             (((!) :(num->bool)->bool)
              (\(x :num).
               (((!) :(num->bool)->bool)
                (\(y :num).
                 (((GEQ :num#num->num#num->bool)
                   ((f :num#num->num#num)
                    ((((,) :num->num->num#num) (x :num)) (y :num))))
                  ((((,) :num->num->num#num) (y :num))
                   ((((-) :num->num->num) (x :num)) (y :num))))))))))
           (x' :num#num)))
         ((GSPEC :(num#num->bool)->num#num->bool)
          (\(v :num#num).
           (((?) :(num->bool)->bool)
            (\(k :num).
             (((?) :(num->bool)->bool)
              (\(j :num).
               ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (k :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) (_0 :num))) (n :num))))
                  ((((IN) :num->(num->bool)->bool) (j :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) (_0 :num)))
                    ((((-) :num->num->num) (n :num)) (k :num))))))
                ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :num#num->num#num->bool)
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num)
                     ((((+) :num->num->num) (x :num)) (y :num)))
                    (x :num)))))))))
            (((GABS :((num#num->num#num)->bool)->num#num->num#num)
              (\(f :num#num->num#num).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 (((!) :(num->bool)->bool)
                  (\(y :num).
                   (((GEQ :num#num->num#num->bool)
                     ((f :num#num->num#num)
                      ((((,) :num->num->num#num) (x :num)) (y :num))))
                    ((((,) :num->num->num#num) (y :num))
                     ((((-) :num->num->num) (x :num)) (y :num))))))))))
             (x' :num#num)))) (x' :num#num)))
        ((((=) :real->real->bool)
          (((GABS :((num#num->real)->bool)->num#num->real)
            (\(f :num#num->real).
             (((!) :(num->bool)->bool)
              (\(k :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 (((GEQ :real->real->bool)
                   ((f :num#num->real)
                    ((((,) :num->num->num#num) (k :num)) (j :num))))
                  (((real_mul :real->real->real)
                    ((real_of_num :num->real)
                     ((binom :num#num->num)
                      ((((,) :num->num->num#num) (n :num)) (k :num)))))
                   (((real_mul :real->real->real)
                     ((c :num->real) (k :num)))
                    (((real_mul :real->real->real)
                      ((real_of_num :num->real)
                       ((binom :num#num->num)
                        ((((,) :num->num->num#num)
                          ((((-) :num->num->num) (n :num)) (k :num)))
                         (j :num)))))
                     (((real_mul :real->real->real)
                       (((real_pow :real->num->real) (x :real))
                        (j :num)))
                      (((real_pow :real->num->real) (y :real))
                       ((((-) :num->num->num)
                         ((((-) :num->num->num) (n :num)) (k :num)))
                        (j :num))))))))))))))
           (((GABS :((num#num->num#num)->bool)->num#num->num#num)
             (\(f :num#num->num#num).
              (((!) :(num->bool)->bool)
               (\(x :num).
                (((!) :(num->bool)->bool)
                 (\(y :num).
                  (((GEQ :num#num->num#num->bool)
                    ((f :num#num->num#num)
                     ((((,) :num->num->num#num) (x :num)) (y :num))))
                   ((((,) :num->num->num#num) (y :num))
                    ((((-) :num->num->num) (x :num)) (y :num))))))))))
            (x' :num#num))))
         (((GABS :((num#num->real)->bool)->num#num->real)
           (\(f :num#num->real).
            (((!) :(num->bool)->bool)
             (\(k :num).
              (((!) :(num->bool)->bool)
               (\(j :num).
                (((GEQ :real->real->bool)
                  ((f :num#num->real)
                   ((((,) :num->num->num#num) (k :num)) (j :num))))
                 (((real_mul :real->real->real)
                   ((real_of_num :num->real)
                    ((binom :num#num->num)
                     ((((,) :num->num->num#num) (n :num)) (k :num)))))
                  (((real_mul :real->real->real)
                    (((real_mul :real->real->real)
                      ((real_of_num :num->real)
                       ((binom :num#num->num)
                        ((((,) :num->num->num#num) (k :num)) (j :num)))))
                     (((real_mul :real->real->real)
                       ((c :num->real) (j :num)))
                      (((real_pow :real->num->real) (x :real))
                       ((((-) :num->num->num) (k :num)) (j :num))))))
                   (((real_pow :real->num->real) (y :real))
                    ((((-) :num->num->num) (n :num)) (k :num))))))))))))
          (x' :num#num))))))))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_GSPEC; IN_ELIM_PAIR_THM]),15;
    (((?) :((num#num->num#num)->bool)->bool)
     (\(k :num#num->num#num).
      ((((/\) :bool->bool->bool)
        (((!) :(num#num->bool)->bool)
         (\(y :num#num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(k :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool)
                      (v :num#num))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (k :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (n :num))))
                      ((((IN) :num->(num->bool)->bool) (j :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) (_0 :num)))
                        ((((-) :num->num->num) (n :num)) (k :num))))))
                    ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool)
               ((k :num#num->num#num) (y :num#num)))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(k :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (k :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) (_0 :num))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                     ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
            ((((=) :num#num->num#num->bool)
              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                (\(f :num#num->num#num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num#num->num#num->bool)
                       ((f :num#num->num#num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((,) :num->num->num#num) (y :num))
                       ((((-) :num->num->num) (x :num)) (y :num))))))))))
               ((k :num#num->num#num) (y :num#num)))) (y :num#num)))))))
       (((!) :(num#num->bool)->bool)
        (\(x' :num#num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
            ((GSPEC :(num#num->bool)->num#num->bool)
             (\(v :num#num).
              (((?) :(num->bool)->bool)
               (\(k :num).
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  ((((SETSPEC :num#num->bool->num#num->bool)
                     (v :num#num))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (k :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) (_0 :num))) (n :num))))
                     ((((IN) :num->(num->bool)->bool) (j :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                   ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :num#num->(num#num->bool)->bool)
              (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                (\(f :num#num->num#num).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   (((!) :(num->bool)->bool)
                    (\(y :num).
                     (((GEQ :num#num->num#num->bool)
                       ((f :num#num->num#num)
                        ((((,) :num->num->num#num) (x :num)) (y :num))))
                      ((((,) :num->num->num#num) (y :num))
                       ((((-) :num->num->num) (x :num)) (y :num))))))))))
               (x' :num#num)))
             ((GSPEC :(num#num->bool)->num#num->bool)
              (\(v :num#num).
               (((?) :(num->bool)->bool)
                (\(k :num).
                 (((?) :(num->bool)->bool)
                  (\(j :num).
                   ((((SETSPEC :num#num->bool->num#num->bool)
                      (v :num#num))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (k :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (n :num))))
                      ((((IN) :num->(num->bool)->bool) (j :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num) (_0 :num)))
                        ((((-) :num->num->num) (n :num)) (k :num))))))
                    ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num#num->num#num->bool)
               ((k :num#num->num#num)
                (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                  (\(f :num#num->num#num).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     (((!) :(num->bool)->bool)
                      (\(y :num).
                       (((GEQ :num#num->num#num->bool)
                         ((f :num#num->num#num)
                          ((((,) :num->num->num#num) (x :num))
                           (y :num))))
                        ((((,) :num->num->num#num) (y :num))
                         ((((-) :num->num->num) (x :num)) (y :num))))))))))
                 (x' :num#num)))) (x' :num#num)))
            ((((=) :real->real->bool)
              (((GABS :((num#num->real)->bool)->num#num->real)
                (\(f :num#num->real).
                 (((!) :(num->bool)->bool)
                  (\(k :num).
                   (((!) :(num->bool)->bool)
                    (\(j :num).
                     (((GEQ :real->real->bool)
                       ((f :num#num->real)
                        ((((,) :num->num->num#num) (k :num)) (j :num))))
                      (((real_mul :real->real->real)
                        ((real_of_num :num->real)
                         ((binom :num#num->num)
                          ((((,) :num->num->num#num) (n :num))
                           (k :num)))))
                       (((real_mul :real->real->real)
                         ((c :num->real) (k :num)))
                        (((real_mul :real->real->real)
                          ((real_of_num :num->real)
                           ((binom :num#num->num)
                            ((((,) :num->num->num#num)
                              ((((-) :num->num->num) (n :num))
                               (k :num))) (j :num)))))
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real) (x :real))
                            (j :num)))
                          (((real_pow :real->num->real) (y :real))
                           ((((-) :num->num->num)
                             ((((-) :num->num->num) (n :num)) (k :num)))
                            (j :num))))))))))))))
               (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                 (\(f :num#num->num#num).
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    (((!) :(num->bool)->bool)
                     (\(y :num).
                      (((GEQ :num#num->num#num->bool)
                        ((f :num#num->num#num)
                         ((((,) :num->num->num#num) (x :num)) (y :num))))
                       ((((,) :num->num->num#num) (y :num))
                        ((((-) :num->num->num) (x :num)) (y :num))))))))))
                (x' :num#num))))
             (((GABS :((num#num->real)->bool)->num#num->real)
               (\(f :num#num->real).
                (((!) :(num->bool)->bool)
                 (\(k :num).
                  (((!) :(num->bool)->bool)
                   (\(j :num).
                    (((GEQ :real->real->bool)
                      ((f :num#num->real)
                       ((((,) :num->num->num#num) (k :num)) (j :num))))
                     (((real_mul :real->real->real)
                       ((real_of_num :num->real)
                        ((binom :num#num->num)
                         ((((,) :num->num->num#num) (n :num)) (k :num)))))
                      (((real_mul :real->real->real)
                        (((real_mul :real->real->real)
                          ((real_of_num :num->real)
                           ((binom :num#num->num)
                            ((((,) :num->num->num#num) (k :num))
                             (j :num)))))
                         (((real_mul :real->real->real)
                           ((c :num->real) (j :num)))
                          (((real_pow :real->num->real) (x :real))
                           ((((-) :num->num->num) (k :num)) (j :num))))))
                       (((real_pow :real->num->real) (y :real))
                        ((((-) :num->num->num) (n :num)) (k :num))))))))))))
              (x' :num#num))))))))))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(\\(x,y). x + y,x):num#num->num#num")),16;
    (((?) :((num#num->num#num)->bool)->bool)
     (\(h :num#num->num#num).
      (((?) :((num#num->num#num)->bool)->bool)
       (\(k :num#num->num#num).
        ((((/\) :bool->bool->bool)
          (((!) :(num#num->bool)->bool)
           (\(y :num#num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(k :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num#num->bool->num#num->bool)
                        (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (k :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (n :num))))
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) (_0 :num)))
                          ((((-) :num->num->num) (n :num)) (k :num))))))
                      ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num#num->(num#num->bool)->bool)
                 ((k :num#num->num#num) (y :num#num)))
                ((GSPEC :(num#num->bool)->num#num->bool)
                 (\(v :num#num).
                  (((?) :(num->bool)->bool)
                   (\(k :num).
                    (((?) :(num->bool)->bool)
                     (\(j :num).
                      ((((SETSPEC :num#num->bool->num#num->bool)
                         (v :num#num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (k :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num) (_0 :num))) (n :num))))
                         ((((IN) :num->(num->bool)->bool) (j :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                       ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
              ((((=) :num#num->num#num->bool)
                ((h :num#num->num#num)
                 ((k :num#num->num#num) (y :num#num)))) (y :num#num)))))))
         (((!) :(num#num->bool)->bool)
          (\(x' :num#num).
           ((((==>) :bool->bool->bool)
             ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
              ((GSPEC :(num#num->bool)->num#num->bool)
               (\(v :num#num).
                (((?) :(num->bool)->bool)
                 (\(k :num).
                  (((?) :(num->bool)->bool)
                   (\(j :num).
                    ((((SETSPEC :num#num->bool->num#num->bool)
                       (v :num#num))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (k :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) (_0 :num))) (n :num))))
                       ((((IN) :num->(num->bool)->bool) (j :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                     ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool)
                ((h :num#num->num#num) (x' :num#num)))
               ((GSPEC :(num#num->bool)->num#num->bool)
                (\(v :num#num).
                 (((?) :(num->bool)->bool)
                  (\(k :num).
                   (((?) :(num->bool)->bool)
                    (\(j :num).
                     ((((SETSPEC :num#num->bool->num#num->bool)
                        (v :num#num))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (k :num))
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num) (_0 :num))) (n :num))))
                        ((((IN) :num->(num->bool)->bool) (j :num))
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num) (_0 :num)))
                          ((((-) :num->num->num) (n :num)) (k :num))))))
                      ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :num#num->num#num->bool)
                 ((k :num#num->num#num)
                  ((h :num#num->num#num) (x' :num#num))))
                (x' :num#num)))
              ((((=) :real->real->bool)
                (((GABS :((num#num->real)->bool)->num#num->real)
                  (\(f :num#num->real).
                   (((!) :(num->bool)->bool)
                    (\(k :num).
                     (((!) :(num->bool)->bool)
                      (\(j :num).
                       (((GEQ :real->real->bool)
                         ((f :num#num->real)
                          ((((,) :num->num->num#num) (k :num))
                           (j :num))))
                        (((real_mul :real->real->real)
                          ((real_of_num :num->real)
                           ((binom :num#num->num)
                            ((((,) :num->num->num#num) (n :num))
                             (k :num)))))
                         (((real_mul :real->real->real)
                           ((c :num->real) (k :num)))
                          (((real_mul :real->real->real)
                            ((real_of_num :num->real)
                             ((binom :num#num->num)
                              ((((,) :num->num->num#num)
                                ((((-) :num->num->num) (n :num))
                                 (k :num))) (j :num)))))
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real) (x :real))
                              (j :num)))
                            (((real_pow :real->num->real) (y :real))
                             ((((-) :num->num->num)
                               ((((-) :num->num->num) (n :num))
                                (k :num))) (j :num))))))))))))))
                 ((h :num#num->num#num) (x' :num#num))))
               (((GABS :((num#num->real)->bool)->num#num->real)
                 (\(f :num#num->real).
                  (((!) :(num->bool)->bool)
                   (\(k :num).
                    (((!) :(num->bool)->bool)
                     (\(j :num).
                      (((GEQ :real->real->bool)
                        ((f :num#num->real)
                         ((((,) :num->num->num#num) (k :num)) (j :num))))
                       (((real_mul :real->real->real)
                         ((real_of_num :num->real)
                          ((binom :num#num->num)
                           ((((,) :num->num->num#num) (n :num))
                            (k :num)))))
                        (((real_mul :real->real->real)
                          (((real_mul :real->real->real)
                            ((real_of_num :num->real)
                             ((binom :num#num->num)
                              ((((,) :num->num->num#num) (k :num))
                               (j :num)))))
                           (((real_mul :real->real->real)
                             ((c :num->real) (j :num)))
                            (((real_pow :real->num->real) (x :real))
                             ((((-) :num->num->num) (k :num)) (j :num))))))
                         (((real_pow :real->num->real) (y :real))
                          ((((-) :num->num->num) (n :num)) (k :num))))))))))))
                (x' :num#num))))))))))))) [18]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(\\(x,y). y,x - y):num#num->num#num")),17;
    (sum:(num#num->bool)->(num#num->real)->real)
    {(k:num),(j:num) | (k:num) IN 0..(n:num) /\ (j:num) IN 0..(k:num)}
    (\((k:num),(j:num)).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((binom:num#num->num)
                                   ((k:num),(j:num))))
          ((real_mul:real->real->real) ((c:num->real) (j:num))
          ((real_pow:real->num->real) (x:real) ((k:num) - (j:num)))))
         ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) =
    (sum:(num#num->bool)->(num#num->real)->real)
    {(k:num),(j:num) | (k:num) IN 0..(n:num) /\
                       (j:num) IN 0..(n:num) - (k:num)}
    (\((k:num),(j:num)).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real) ((c:num->real) (k:num))
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((n:num) - (k:num),(j:num))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (x:real) (j:num))
         ((real_pow:real->num->real) (y:real)
         ((n:num) - (k:num) - (j:num))))))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES),18;
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (sum:(num->bool)->(num->real)->real) (0..(k:num))
         (\(x':num).
              (real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((n:num),(k:num))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)((binom:num#num->num)
                                        ((k:num),(x':num))))
               ((real_mul:real->real->real) ((c:num->real) (x':num))
               ((real_pow:real->num->real) (x:real)
               ((k:num) - (x':num)))))
              ((real_pow:real->num->real) (y:real) ((n:num) - (k:num)))))) =
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (sum:(num->bool)->(num->real)->real) (0..(n:num) - (k:num))
         (\(x':num).
              (real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((n:num),(k:num))))
              ((real_mul:real->real->real) ((c:num->real) (k:num))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((n:num) - (k:num),(x':num))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (x':num))
              ((real_pow:real->num->real) (y:real)
              ((n:num) - (k:num) - (x':num)))))))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUM_SUM_PRODUCT; FINITE_NUMSEG]),19;
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real)
          ((sum:(num->bool)->(num->real)->real) (0..(k:num))
          (\(l:num).
               (real_mul:real->real->real)
               ((real_of_num:num->real)((binom:num#num->num)
                                       ((k:num),(l:num))))
               ((real_mul:real->real->real) ((c:num->real) (l:num))
               ((real_pow:real->num->real) (x:real)
               ((k:num) - (l:num))))))
         ((real_pow:real->num->real) (y:real) ((n:num) - (k:num))))) =
    (sum:(num->bool)->(num->real)->real) (0..(n:num))
    (\(k:num).
         (real_mul:real->real->real)
         ((real_of_num:num->real)((binom:num#num->num)
                                 ((n:num),(k:num))))
         ((real_mul:real->real->real) ((c:num->real) (k:num))
         ((sum:(num->bool)->(num->real)->real) (0..(n:num) - (k:num))
         (\(k':num).
              (real_mul:real->real->real)
              ((real_of_num:num->real)((binom:num#num->num)
                                      ((n:num) - (k:num),(k':num))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k':num))
              ((real_pow:real->num->real) (y:real)
              ((n:num) - (k:num) - (k':num)))))))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SUM_LMUL; GSYM SUM_RMUL]),20;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_BINOMIAL_THEOREM]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Numerical computation of binom.                                           *)
(* ------------------------------------------------------------------------- *)

let NUM_BINOM_CONV =
  let pth_step = Miz3_inline.prove
   (`binom(n,k) = y
     ==> k <= n
         ==> (SUC n) * y = ((n + 1) - k) * x ==> binom(SUC n,k) = x`,
    ("@binding:Library/binomial.ml:344:17:__miz3_local_16659:0", {miz|parameter y n k x be num;
(binom:num#num->num) ((n:num),(k:num)) = (y:num)
==> (k:num) <= (n:num)
==> (SUC:num->num) (n:num) * (y:num) =
    (((n:num) + 1) - (k:num)) * (x:num)
==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) = (x:num) [1]
proof
  (k:num) <= (n:num)
  ==> (n:num) + 1 <= (k:num) \/
      (binom:num#num->num) ((n:num) + 1,(k:num)) = (x:num)
  ==> (binom:num#num->num) ((n:num) + 1,(k:num)) = (x:num) [2]
    by ARITH_TAC;
  (k:num) <= (n:num)
  ==> (SUC:num->num) (n:num) * (binom:num#num->num) ((n:num),(k:num)) =
      (((n:num) + 1) - (k:num)) * (x:num)
  ==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) = (x:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; GSYM BINOM_TOP_STEP; EQ_MULT_LCANCEL; SUB_EQ_0]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),3;
|miz}))
  and pth_0 = Miz3_inline.prove
   (`n < k ==> binom(n,k) = 0`,
    ("@binding:Library/binomial.ml:351:14:__miz3_local_16913:0", {miz|parameter n k be num;
(n:num) < (k:num) ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [1] by REWRITE_TAC [BINOM_LT];
|miz}))
  and pth_1 = Miz3_inline.prove
   (`binom(n,n) = 1`,
    ("@binding:Library/binomial.ml:354:14:__miz3_local_16992:0", {miz|parameter n be num;
(binom:num#num->num) ((n:num),(n:num)) = 1 [1] by REWRITE_TAC [BINOM_REFL];
|miz}))
  and pth_swap = Miz3_inline.prove
   (`k <= n ==> binom(n,k) = binom(n,n - k)`,
    ("@binding:Library/binomial.ml:357:17:__miz3_local_17066:0", {miz|parameter n k be num;
(k:num) <= (n:num)
==> (binom:num#num->num) ((n:num),(k:num)) =
    (binom:num#num->num) ((n:num),(n:num) - (k:num)) [1] by MESON_TAC [BINOM_SYM];
|miz}))
  and k_tm = `k:num` and n_tm = `n:num`
  and x_tm = `x:num` and y_tm = `y:num`
  and binom_tm = `binom` in
  let rec BINOM_RULE(n,k) =
    if n </ k then
      let th = INST [mk_numeral n,n_tm; mk_numeral k,k_tm] pth_0 in
      MP_CONV NUM_LT_CONV th
    else if n =/ k then
      INST [mk_numeral n,n_tm] pth_1
    else if num 2 */ k </ n then
      let th1 = INST [mk_numeral n,n_tm; mk_numeral k,k_tm] pth_swap in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV (lhand(concl th1)))) in
      let th3 = CONV_RULE(funpow 3 RAND_CONV NUM_SUB_CONV) th2 in
      TRANS th3 (BINOM_RULE(n,n -/ k))
    else
      let th1 = BINOM_RULE(n -/ num 1,k) in
      let y = dest_numeral(rand(concl th1)) in
      let x = (n // (n -/ k)) */ y in
      let th2 = INST [mk_numeral(n -/ num 1),n_tm; mk_numeral k,k_tm;
                      mk_numeral x,x_tm; mk_numeral y,y_tm] pth_step in
      let th3 = MP_CONV NUM_REDUCE_CONV (MP_CONV NUM_LE_CONV (MP th2 th1)) in
      CONV_RULE (LAND_CONV(RAND_CONV(LAND_CONV NUM_SUC_CONV))) th3 in
  fun tm ->
    let bop,nkp = dest_comb tm in
    if bop <> binom_tm then failwith "NUM_BINOM_CONV" else
    let nt,kt = dest_pair nkp in
    BINOM_RULE(dest_numeral nt,dest_numeral kt);;

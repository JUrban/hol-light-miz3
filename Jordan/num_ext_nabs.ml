unambiguous_interface();;

let INT_NUM = Miz3_inline.prove(`!u. (integer (real_of_num u))`,
        ("@binding:Jordan/num_ext_nabs.ml:3:4:INT_NUM:0", {miz|forall u. integer (&.u)
proof
  forall u. exists n. &.u = &.n \/ &.u = --. (&.n) [sufficient]
  proof
    let u be num;
    take u;
  qed by MESON_TAC [];
qed by REWRITE_TAC [is_int], sufficient;
|miz}));;

let INT_NUM_REAL = Miz3_inline.prove(`!u. (real_of_int (int_of_num u) = real_of_num u)`,
        ("@binding:Jordan/num_ext_nabs.ml:7:4:INT_NUM_REAL:0", {miz|forall u. real_of_int (&:u) = &.u
proof
  forall u. real_of_int (int_of_real (&.u)) = &.u [sufficient]
  proof
    let u be num;
  qed by MESON_TAC [INT_NUM; int_rep];
qed by REWRITE_TAC [int_of_num], sufficient;
|miz}));;

let INT_IS_INT = Miz3_inline.prove(`!(a:int). (integer (real_of_int a))`,
        ("@binding:Jordan/num_ext_nabs.ml:11:4:INT_IS_INT:0", {miz|forall a. integer (real_of_int a) by REWRITE_TAC [int_rep; int_abstr];
|miz}));;

let INT_OF_NUM_DEST = Miz3_inline.prove(`!a n. ((real_of_int a = (real_of_num n)) =
                (a = int_of_num n))`,
        ("@binding:Jordan/num_ext_nabs.ml:14:4:INT_OF_NUM_DEST:0", {miz|!(a:int) (n:num).
    ((real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num)) =
    (a:int) =
    (int_of_num:num->int)(n:num) [1]
proof
  !(a:int) (n:num).
      ((real_of_int:int->real) (a:int) =
       (real_of_num:num->real)(n:num)) =
      (real_of_int:int->real) (a:int) =
      (real_of_int:int->real) ((int_of_num:num->int)(n:num)) [2]
  proof
    let a be int;
    let n be num;
    (integer:real->bool) ((real_of_num:num->real)(n:num))
    ==> ((real_of_int:int->real) (a:int) =
         (real_of_num:num->real)(n:num)) =
        (real_of_int:int->real) (a:int) =
        (real_of_int:int->real)
        ((int_of_real:real->int) ((real_of_num:num->real)(n:num))) [3]
    proof
      assume (integer:real->bool) ((real_of_num:num->real)(n:num)) [4];
      (integer:real->bool) ((real_of_num:num->real)(n:num))
      ==> ((real_of_int:int->real) (a:int) =
           (real_of_num:num->real)(n:num)) =
          (real_of_int:int->real) (a:int) =
          (real_of_int:int->real)
          ((int_of_real:real->int) ((real_of_num:num->real)(n:num))) [5]
        from SIMP_TAC [int_rep];
    qed by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),4,5;
    ((real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num)) =
    (real_of_int:int->real) (a:int) =
    (real_of_int:int->real)
    ((int_of_real:real->int) ((real_of_num:num->real)(n:num))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC (parse_term "n:num") INT_NUM)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_of_num]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_eq]),2;
|miz}));;

let INT_REP = Miz3_inline.prove(`!a. ?n m. (a = (int_of_num n) - (int_of_num m))`,
        ("@binding:Jordan/num_ext_nabs.ml:23:4:INT_REP:0", {miz|!(a:int).
    ?(n:num) (m:num).
        (a:int) =
        (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
        ((int_of_num:num->int)(m:num)) [1]
proof
  let a be int;
  !(n:num).
      (real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num) \/
      (real_of_int:int->real) (a:int) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (?(n:num) (m:num).
               (a:int) =
               (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)(m:num))) [2]
  proof
    let n be num;
    assume (real_of_int:int->real) (a:int) =
           (real_of_num:num->real)(n:num) \/
           (real_of_int:int->real) (a:int) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [3];
    (real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num)
    ==> (?(n:num) (m:num).
             (a:int) =
             (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_of_num:num->int)(m:num))) [4]
    proof
      assume (real_of_int:int->real) (a:int) =
             (real_of_num:num->real)(n:num) [5];
      (a:int) =
      (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)0) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INT_SUB_RZERO; GSYM INT_OF_NUM_DEST]),5;
      ?(m:num).
          (a:int) =
          (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_of_num:num->int)(m:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),5,7;
    (real_of_int:int->real) (a:int) =
    (real_neg:real->real) ((real_of_num:num->real)(n:num))
    ==> (?(n:num) (m:num).
             (a:int) =
             (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_of_num:num->int)(m:num))) [8]
    proof
      assume (real_of_int:int->real) (a:int) =
             (real_neg:real->real) ((real_of_num:num->real)(n:num)) [9];
      (real_of_int:int->real) (a:int) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [10]
        from REWRITE_TAC
  [GSYM REAL_NEG_EQ; GSYM INT_NEG_EQ; GSYM int_neg_th; GSYM INT_OF_NUM_DEST];
      (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),9,10;
      (a:int) =
      (int_sub:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)(n:num)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_SUB_LZERO]),9,11;
      ?(m:num).
          (a:int) =
          (int_sub:int->int->int) ((int_of_num:num->int)0)
          ((int_of_num:num->int)(m:num)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),9,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),9,13;
  qed by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),3,4,8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tt = REWRITE_RULE [is_int] (SPEC (parse_term \"a:int\") INT_IS_INT) in\nCHOOSE_TAC tt"),2;
|miz}));;

let INT_REP2 = Miz3_inline.prove( `!a. ?n. ((a = (&: n)) \/ (a = (--: (&: n))))`,
("@binding:Jordan/num_ext_nabs.ml:37:4:INT_REP2:0", {miz|!(a:int).
    ?(n:num).
        (a:int) = (int_of_num:num->int)(n:num) \/
        (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [1]
proof
  let a be int;
  !(n:num).
      (real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num) \/
      (real_of_int:int->real) (a:int) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (a:int) = (int_of_num:num->int)(n:num) \/
               (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n:num))) [2]
  proof
    let n be num;
    assume (real_of_int:int->real) (a:int) =
           (real_of_num:num->real)(n:num) \/
           (real_of_int:int->real) (a:int) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [3];
    (real_of_int:int->real) (a:int) = (real_of_num:num->real)(n:num)
    ==> (?(n:num).
             (a:int) = (int_of_num:num->int)(n:num) \/
             (a:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n:num))) [4]
    proof
      assume (real_of_int:int->real) (a:int) =
             (real_of_num:num->real)(n:num) [5];
      (a:int) = (int_of_num:num->int)(n:num) \/
      (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM INT_OF_NUM_DEST]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),5,6;
    (real_of_int:int->real) (a:int) =
    (real_neg:real->real) ((real_of_num:num->real)(n:num))
    ==> (?(n:num).
             (a:int) = (int_of_num:num->int)(n:num) \/
             (a:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n:num))) [7]
    proof
      assume (real_of_int:int->real) (a:int) =
             (real_neg:real->real) ((real_of_num:num->real)(n:num)) [8];
      (real_of_int:int->real) ((int_neg:int->int) (a:int)) =
      (real_of_num:num->real)(n:num)
      ==> (a:int) = (int_of_num:num->int)(n:num) \/
          (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [9]
      proof
        assume (real_of_int:int->real) ((int_neg:int->int) (a:int)) =
               (real_of_num:num->real)(n:num) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM INT_NEG_EQ; GSYM INT_OF_NUM_DEST]),8,10;
      (a:int) = (int_of_num:num->int)(n:num) \/
      (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (H_REWRITE_RULE [THM (GSYM REAL_NEG_EQ); THM (GSYM int_neg_th)] (HYP_INT 0)),8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),8,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),3,4,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let tt = REWRITE_RULE [is_int] (SPEC (parse_term \"a:int\") INT_IS_INT) in\nCHOOSE_TAC tt"),2;
|miz}));;



(* ------------------------------------------------------------------ *)
(* nabs : int -> num gives the natural number abs. value of an int *)
(* ------------------------------------------------------------------ *)


let nabs = new_definition(`nabs n = @u. ((n = int_of_num u) \/ (n =
        int_neg (int_of_num u)))`);;

let NABS_POS = Miz3_inline.prove(`!u. (nabs (int_of_num u)) = u`,
        ("@binding:Jordan/num_ext_nabs.ml:60:4:NABS_POS:0", {miz|!(u:num). (nabs:int->num) ((int_of_num:num->int)(u:num)) = (u:num) [1]
proof
  !(y:num) (u:num).
      (real_of_num:num->real)(u:num) = (real_of_num:num->real)(y:num)
      ==> (y:num) = (u:num) [2]
  proof
    let y u be num;
    (real_of_num:num->real)(u:num) = (real_of_num:num->real)(y:num)
    ==> (y:num) = (u:num) [3] by MESON_TAC [REAL_OF_NUM_EQ];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_NUM_REAL]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "thenl_\n  (then_\n     (thenl_\n        (then_\n           (then_\n              (then_ (then_ GEN_TAC (REWRITE_TAC [nabs]))\n                 (MATCH_MP_TAC SELECT_UNIQUE)) (then_ GEN_TAC BETA_TAC))\n           EQ_TAC)\n        [TAUT_TAC (parse_term \" ((A==>C)/\\\\ (B==>C)) ==> (A\\\\/B ==>C) \");\n        MESON_TAC []]) CONJ_TAC)\n  (let branch2 =\n     then_\n       (then_\n          (then_ (REWRITE_TAC [int_eq; int_neg_th; INT_NUM_REAL])\n             (REWRITE_TAC\n                [prove\n                   ((parse_term\n                       \"! u y.(((real_of_num u) = --(real_of_num y))=\\n                ((real_of_num u) +(real_of_num y) = (&0)))\"),\n                     REAL_ARITH_TAC)]))\n          (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]))\n       (MESON_TAC [ADD_EQ_0]) in\n   [REWRITE_TAC [int_eq; INT_NUM_REAL]; branch2])"),2;
|miz}));;

let NABS_NEG = Miz3_inline.prove(`!n. (nabs (-- (int_of_num n))) = n`,
        ("@binding:Jordan/num_ext_nabs.ml:78:4:NABS_NEG:0", {miz|!(n:num).
    (nabs:int->num) ((int_neg:int->int) ((int_of_num:num->int)(n:num))) =
    (n:num) [1]
proof
  !(y:num) (n:num).
      (real_of_int:int->real)
      ((int_neg:int->int) ((int_of_num:num->int)(n:num))) =
      (real_of_int:int->real)
      ((int_neg:int->int) ((int_of_num:num->int)(y:num)))
      ==> (y:num) = (n:num) [2]
  proof
    let y n be num;
    (real_of_num:num->real)(n:num) = (real_of_num:num->real)(y:num)
    ==> (y:num) = (n:num) [3] by MESON_TAC [REAL_OF_NUM_EQ];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_NUM_REAL; int_neg_th; REAL_NEG_EQ; REAL_NEG_NEG]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "thenl_\n  (then_\n     (thenl_\n        (then_\n           (then_\n              (then_ (then_ GEN_TAC (REWRITE_TAC [nabs]))\n                 (MATCH_MP_TAC SELECT_UNIQUE)) (then_ GEN_TAC BETA_TAC))\n           EQ_TAC)\n        [TAUT_TAC (parse_term \" ((A==>C)/\\\\ (B==>C)) ==> (A\\\\/B ==>C) \");\n        MESON_TAC []]) CONJ_TAC)\n  (let branch1 =\n     then_\n       (then_\n          (then_ (REWRITE_TAC [int_eq; int_neg_th; INT_NUM_REAL])\n             (REWRITE_TAC\n                [prove\n                   ((parse_term\n                       \"! u y.((--(real_of_num u) = (real_of_num y))=\\n                ((real_of_num u) +(real_of_num y) = (&0)))\"),\n                     REAL_ARITH_TAC)]))\n          (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]))\n       (MESON_TAC [ADD_EQ_0]) in\n   [branch1; REWRITE_TAC [int_eq; INT_NUM_REAL]])"),2;
|miz}));;



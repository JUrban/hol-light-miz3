(* ========================================================================= *)
(* More basic properties of the reals.                                       *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*              (c) Copyright, Valentina Bruno 2010                          *)
(* ========================================================================= *)

needs "realarith.ml";;

(* ------------------------------------------------------------------------- *)
(* Additional commutativity properties of the inclusion map.                 *)
(* ------------------------------------------------------------------------- *)

let REAL_OF_NUM_LT = Miz3_inline.prove
 (`!m n. &m < &n <=> m < n`,
  ("@binding:real.ml:17:4:REAL_OF_NUM_LT:0", {miz|!(m:num) (n:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    ((m:num) < (n:num)) [1] by REWRITE_TAC [real_lt; GSYM NOT_LE; REAL_OF_NUM_LE];
|miz}));;

let REAL_OF_NUM_GE = Miz3_inline.prove
 (`!m n. &m >= &n <=> m >= n`,
  ("@binding:real.ml:21:4:REAL_OF_NUM_GE:0", {miz|!(m:num) (n:num).
    (real_ge:real->real->bool) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    ((m:num) >= (n:num)) [1] by REWRITE_TAC [GE; real_ge; REAL_OF_NUM_LE];
|miz}));;

let REAL_OF_NUM_GT = Miz3_inline.prove
 (`!m n. &m > &n <=> m > n`,
  ("@binding:real.ml:25:4:REAL_OF_NUM_GT:0", {miz|!(m:num) (n:num).
    (real_gt:real->real->bool) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    ((m:num) > (n:num)) [1] by REWRITE_TAC [GT; real_gt; REAL_OF_NUM_LT];
|miz}));;

let REAL_OF_NUM_MAX = Miz3_inline.prove
 (`!m n. max (&m) (&n) = &(MAX m n)`,
  ("@binding:real.ml:29:4:REAL_OF_NUM_MAX:0", {miz|!(m:num) (n:num).
    (real_max:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)((MAX:num->num->num) (m:num) (n:num)) [1] by REWRITE_TAC [REAL_OF_NUM_LE; MAX; real_max; GSYM COND_RAND];
|miz}));;

let REAL_OF_NUM_MIN = Miz3_inline.prove
 (`!m n. min (&m) (&n) = &(MIN m n)`,
  ("@binding:real.ml:33:4:REAL_OF_NUM_MIN:0", {miz|!(m:num) (n:num).
    (real_min:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)((MIN:num->num->num) (m:num) (n:num)) [1] by REWRITE_TAC [REAL_OF_NUM_LE; MIN; real_min; GSYM COND_RAND];
|miz}));;

let REAL_OF_NUM_SUC = Miz3_inline.prove
 (`!n. &n + &1 = &(SUC n)`,
  ("@binding:real.ml:37:4:REAL_OF_NUM_SUC:0", {miz|!(n:num).
    (real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1) =
    (real_of_num:num->real)((SUC:num->num) (n:num)) [1] by REWRITE_TAC [ADD1; REAL_OF_NUM_ADD];
|miz}));;

let REAL_OF_NUM_SUB = Miz3_inline.prove
 (`!m n. m <= n ==> (&n - &m = &(n - m))`,
  ("@binding:real.ml:41:4:REAL_OF_NUM_SUB:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(m:num)) =
        (real_of_num:num->real)((n:num) - (m:num)) [1]
proof
  !(n:num) (m:num).
      (m:num) <= (n:num)
      ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)(m:num)) =
          (real_of_num:num->real)((n:num) - (m:num)) [2]
  proof
    let n m be num;
    !(d:num).
        (n:num) = (m:num) + (d:num)
        ==> (real_sub:real->real->real)
            ((real_of_num:num->real)(n:num))
            ((real_of_num:num->real)(m:num)) =
            (real_of_num:num->real)((n:num) - (m:num)) [3]
    proof
      let d be num;
      assume (n:num) = (m:num) + (d:num) [4];
      (real_add:real->real->real) ((real_of_num:num->real)(d:num))
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_neg:real->real) ((real_of_num:num->real)(m:num)))) =
      (real_of_num:num->real)(d:num) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [REAL_ADD_LINV; REAL_ADD_SYM; REAL_ADD_LID]),4;
      (real_sub:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(d:num))
      ((real_of_num:num->real)(m:num)))
      ((real_of_num:num->real)(m:num)) =
      (real_of_num:num->real)(d:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_sub; GSYM REAL_ADD_ASSOC]),4,5;
      (real_sub:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(d:num)))
      ((real_of_num:num->real)(m:num)) =
      (real_of_num:num->real)(d:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),4,6;
      (real_sub:real->real->real)
      ((real_of_num:num->real)((m:num) + (d:num)))
      ((real_of_num:num->real)(m:num)) =
      (real_of_num:num->real)(d:num) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),4,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD_SUB2]),4,8;
    (?(d:num). (n:num) = (m:num) + (d:num))
    ==> (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(m:num)) =
        (real_of_num:num->real)((n:num) - (m:num)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_OF_NUM_SUB_CASES = Miz3_inline.prove
 (`!m n. &m - &n = if n <= m then &(m - n) else -- &(n - m)`,
  ("@binding:real.ml:50:4:REAL_OF_NUM_SUB_CASES:0", {miz|!(m:num) (n:num).
    (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)) =
    (if (n:num) <= (m:num)
     then (real_of_num:num->real)((m:num) - (n:num))
     else (real_neg:real->real)
          ((real_of_num:num->real)((n:num) - (m:num)))) [1]
proof
  !(n:num) (m:num).
      (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)) =
      (if (n:num) <= (m:num)
       then (real_of_num:num->real)((m:num) - (n:num))
       else (real_neg:real->real)
            ((real_of_num:num->real)((n:num) - (m:num)))) [2]
  proof
    let n m be num;
    (n:num) <= (m:num)
    ==> (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(n:num)) =
        (real_of_num:num->real)((m:num) - (n:num)) [3]
    proof
      assume (n:num) <= (m:num) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_OF_NUM_SUB]),4;
    ~((n:num) <= (m:num))
    ==> (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(n:num)) =
        (real_neg:real->real)
        ((real_of_num:num->real)((n:num) - (m:num))) [5]
    proof
      assume ~((n:num) <= (m:num)) [6];
      (m:num) <= (n:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE_CASES]),6;
      (real_sub:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num)) =
      (real_of_num:num->real)((n:num) - (m:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_OF_NUM_SUB),6,7;
      (real_neg:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num))) =
      (real_neg:real->real)
      ((real_of_num:num->real)((n:num) - (m:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),6,8;
      (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)) =
      (real_neg:real->real)
      ((real_of_num:num->real)((n:num) - (m:num))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_NEG_SUB]),6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_SUB]),6,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_OF_NUM_CLAUSES = Miz3_inline.prove
 (`(!m n. &m:real = &n <=> m = n) /\
   (!m n. &m:real >= &n <=> m >= n) /\
   (!m n. &m:real > &n <=> m > n) /\
   (!m n. &m:real <= &n <=> m <= n) /\
   (!m n. &m:real < &n <=> m < n) /\
   (!m n. max (&m) (&n):real = &(MAX m n)) /\
   (!m n. min (&m) (&n):real = &(MIN m n)) /\
   (!m n. &m + &n:real = &(m + n)) /\
   (!m n. &m * &n:real = &(m * n)) /\
   (!x n. (&x:real) pow n = &(x EXP n))`,
  ("@binding:real.ml:56:4:REAL_OF_NUM_CLAUSES:0", {miz|(!(m:num) (n:num).
     ((real_of_num:num->real)(m:num) = (real_of_num:num->real)(n:num)) =
     (m:num) =
     (n:num)) /\
(!(m:num) (n:num).
     (real_ge:real->real->bool) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     ((m:num) >= (n:num))) /\
(!(m:num) (n:num).
     (real_gt:real->real->bool) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     ((m:num) > (n:num))) /\
(!(m:num) (n:num).
     (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     ((m:num) <= (n:num))) /\
(!(m:num) (n:num).
     (real_lt:real->real->bool) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     ((m:num) < (n:num))) /\
(!(m:num) (n:num).
     (real_max:real->real->real) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     (real_of_num:num->real)((MAX:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (real_min:real->real->real) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     (real_of_num:num->real)((MIN:num->num->num) (m:num) (n:num))) /\
(!(m:num) (n:num).
     (real_add:real->real->real) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     (real_of_num:num->real)((m:num) + (n:num))) /\
(!(m:num) (n:num).
     (real_mul:real->real->real) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)) =
     (real_of_num:num->real)((m:num) * (n:num))) /\
(!(x:num) (n:num).
     (real_pow:real->num->real) ((real_of_num:num->real)(x:num))
     (n:num) =
     (real_of_num:num->real)((x:num) EXP (n:num))) [1] by REWRITE_TAC
  [REAL_OF_NUM_EQ;
  REAL_OF_NUM_GE;
  REAL_OF_NUM_GT;
  REAL_OF_NUM_LE;
  REAL_OF_NUM_LT;
  REAL_OF_NUM_MAX;
  REAL_OF_NUM_MIN;
  REAL_OF_NUM_ADD;
  REAL_OF_NUM_MUL;
  REAL_OF_NUM_POW];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few theorems we need to prove explicitly for later.                     *)
(* ------------------------------------------------------------------------- *)

let REAL_MUL_AC = Miz3_inline.prove
 (`(m * n = n * m) /\
   ((m * n) * p = m * (n * p)) /\
   (m * (n * p) = n * (m * p))`,
  ("@binding:real.ml:76:4:REAL_MUL_AC:0", {miz|parameter n m p be real;
(real_mul:real->real->real) (m:real) (n:real) =
(real_mul:real->real->real) (n:real) (m:real) /\
(real_mul:real->real->real)
((real_mul:real->real->real) (m:real) (n:real))
(p:real) =
(real_mul:real->real->real) (m:real)
((real_mul:real->real->real) (n:real) (p:real)) /\
(real_mul:real->real->real) (m:real)
((real_mul:real->real->real) (n:real) (p:real)) =
(real_mul:real->real->real) (n:real)
((real_mul:real->real->real) (m:real) (p:real)) [1]
proof
  (real_mul:real->real->real) (m:real) (n:real) =
  (real_mul:real->real->real) (n:real) (m:real) [2]
    by MATCH_ACCEPT_TAC REAL_MUL_SYM;
  (real_mul:real->real->real)
  ((real_mul:real->real->real) (m:real) (n:real)) =
  (real_mul:real->real->real)
  ((real_mul:real->real->real) (n:real) (m:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),2;
  (real_mul:real->real->real)
  ((real_mul:real->real->real) (m:real) (n:real))
  (p:real) =
  (real_mul:real->real->real)
  ((real_mul:real->real->real) (n:real) (m:real))
  (p:real) [4] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_ASSOC; EQT_INTRO (SPEC_ALL REAL_MUL_SYM)]),4;
|miz}));;

let REAL_ADD_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x + y) * z = x * z + y * z`,
  ("@binding:real.ml:83:4:REAL_ADD_RDISTRIB:0", {miz|!(x:real) (y:real) (z:real).
    (real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) (y:real))
    (z:real) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real)) [1] by MESON_TAC [REAL_MUL_SYM; REAL_ADD_LDISTRIB];
|miz}));;

let REAL_LT_LADD_IMP = Miz3_inline.prove
 (`!x y z. y < z ==> x + y < x + z`,
  ("@binding:real.ml:87:4:REAL_LT_LADD_IMP:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real) (x:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1]
proof
  !(y:real) (x:real) (z:real).
      (real_lt:real->real->bool) (y:real) (z:real)
      ==> (real_lt:real->real->bool)
          ((real_add:real->real->real) (x:real) (y:real))
          ((real_add:real->real->real) (x:real) (z:real)) [2]
  proof
    let y x z be real;
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real) (x:real) (z:real)))
    ((real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real) (x:real) (y:real)))
    ==> (real_le:real->real->bool) (z:real) (y:real) [3]
      by REWRITE_TAC [REAL_ADD_ASSOC; REAL_ADD_LINV; REAL_ADD_LID];
    (!(x':real).
         (real_le:real->real->bool)
         ((real_add:real->real->real) (x':real)
         ((real_add:real->real->real) (x:real) (z:real)))
         ((real_add:real->real->real) (x':real)
         ((real_add:real->real->real) (x:real) (y:real))))
    ==> (real_le:real->real->bool) (z:real) (y:real) [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "--x")))),3;
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) (z:real))
    ((real_add:real->real->real) (x:real) (y:real))
    ==> (real_le:real->real->bool) (z:real) (y:real) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LE_LADD_IMP))),4;
    ~(real_lt:real->real->bool)
     ((real_add:real->real->real) (x:real) (y:real))
     ((real_add:real->real->real) (x:real) (z:real))
    ==> ~(real_lt:real->real->bool) (y:real) (z:real) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_lt]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_LT_MUL = Miz3_inline.prove
 (`!x y. &0 < x /\ &0 < y ==> &0 < x * y`,
  ("@binding:real.ml:95:4:REAL_LT_MUL:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) [1]
proof
  let x y be real;
  ~((y:real) = (real_of_num:num->real)0)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> ~((x:real) = (real_of_num:num->real)0)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) /\
      ~((real_mul:real->real->real) (x:real) (y:real) =
        (real_of_num:num->real)0) [2]
  proof
    assume ~((y:real) = (real_of_num:num->real)0) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [6];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ENTIRE]),6,5,4,3,8;
  ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   ~((x:real) = (real_of_num:num->real)0)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
  ~((y:real) = (real_of_num:num->real)0)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) /\
      ~((real_mul:real->real->real) (x:real) (y:real) =
        (real_of_num:num->real)0) [9]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   ~((real_of_num:num->real)0 = (x:real))) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
  ~((real_of_num:num->real)0 = (y:real))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) /\
      ~((real_of_num:num->real)0 =
        (real_mul:real->real->real) (x:real) (y:real)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LT_LE]),10;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tactic version of REAL_ARITH.                                             *)
(* ------------------------------------------------------------------------- *)

let REAL_ARITH_TAC = CONV_TAC REAL_ARITH;;

(* ------------------------------------------------------------------------- *)
(* Prove all the linear theorems we can blow away automatically.             *)
(* ------------------------------------------------------------------------- *)

let REAL_EQ_ADD_LCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = x) <=> (y = &0)`,
  ("@binding:real.ml:112:4:REAL_EQ_ADD_LCANCEL_0:0", {miz|!(x:real) (y:real).
    ((real_add:real->real->real) (x:real) (y:real) = (x:real)) =
    (y:real) =
    (real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_EQ_ADD_RCANCEL_0 = Miz3_inline.prove
 (`!x y. (x + y = y) <=> (x = &0)`,
  ("@binding:real.ml:116:4:REAL_EQ_ADD_RCANCEL_0:0", {miz|!(x:real) (y:real).
    ((real_add:real->real->real) (x:real) (y:real) = (y:real)) =
    (x:real) =
    (real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = &0) <=> (x = --y)`,
  ("@binding:real.ml:120:4:REAL_LNEG_UNIQ:0", {miz|!(x:real) (y:real).
    ((real_add:real->real->real) (x:real) (y:real) =
     (real_of_num:num->real)0) =
    (x:real) =
    (real_neg:real->real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_RNEG_UNIQ = Miz3_inline.prove
 (`!x y. (x + y = &0) <=> (y = --x)`,
  ("@binding:real.ml:124:4:REAL_RNEG_UNIQ:0", {miz|!(x:real) (y:real).
    ((real_add:real->real->real) (x:real) (y:real) =
     (real_of_num:num->real)0) =
    (y:real) =
    (real_neg:real->real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_LMUL = Miz3_inline.prove
 (`!x y. --(x * y) = (--x) * y`,
  ("@binding:real.ml:128:4:REAL_NEG_LMUL:0", {miz|!(x:real) (y:real).
    (real_neg:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_neg:real->real) (x:real))
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_RMUL = Miz3_inline.prove
 (`!x y. --(x * y) = x * (--y)`,
  ("@binding:real.ml:132:4:REAL_NEG_RMUL:0", {miz|!(x:real) (y:real).
    (real_neg:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) (x:real)
    ((real_neg:real->real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_MUL2 = Miz3_inline.prove
 (`!x y. (--x) * (--y) = x * y`,
  ("@binding:real.ml:136:4:REAL_NEG_MUL2:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) =
    (real_mul:real->real->real) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_LADD = Miz3_inline.prove
 (`!x y z. (x + y) < (x + z) <=> y < z`,
  ("@binding:real.ml:140:4:REAL_LT_LADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) (y:real))
    ((real_add:real->real->real) (x:real) (z:real)) =
    (real_lt:real->real->bool) (y:real) (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_RADD = Miz3_inline.prove
 (`!x y z. (x + z) < (y + z) <=> x < y`,
  ("@binding:real.ml:144:4:REAL_LT_RADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) (z:real))
    ((real_add:real->real->real) (y:real) (z:real)) =
    (real_lt:real->real->bool) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ANTISYM = Miz3_inline.prove
 (`!x y. ~(x < y /\ y < x)`,
  ("@binding:real.ml:148:4:REAL_LT_ANTISYM:0", {miz|!(x:real) (y:real).
    ~((real_lt:real->real->bool) (x:real) (y:real) /\
      (real_lt:real->real->bool) (y:real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_GT = Miz3_inline.prove
 (`!x y. x < y ==> ~(y < x)`,
  ("@binding:real.ml:152:4:REAL_LT_GT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> ~(real_lt:real->real->bool) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NOT_EQ = Miz3_inline.prove
 (`!x y. ~(x = y) <=> x < y \/ y < x`,
  ("@binding:real.ml:156:4:REAL_NOT_EQ:0", {miz|!(x:real) (y:real).
    ~((x:real) = (y:real)) =
    ((real_lt:real->real->bool) (x:real) (y:real) \/
     (real_lt:real->real->bool) (y:real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NOT_LE = Miz3_inline.prove
 (`!x y. ~(x <= y) <=> y < x`,
  ("@binding:real.ml:160:4:REAL_NOT_LE:0", {miz|!(x:real) (y:real).
    ~(real_le:real->real->bool) (x:real) (y:real) =
    (real_lt:real->real->bool) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LET_ANTISYM = Miz3_inline.prove
 (`!x y. ~(x <= y /\ y < x)`,
  ("@binding:real.ml:164:4:REAL_LET_ANTISYM:0", {miz|!(x:real) (y:real).
    ~((real_le:real->real->bool) (x:real) (y:real) /\
      (real_lt:real->real->bool) (y:real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_LT0 = Miz3_inline.prove
 (`!x. (--x) < &0 <=> &0 < x`,
  ("@binding:real.ml:168:4:REAL_NEG_LT0:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_of_num:num->real)0) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_GT0 = Miz3_inline.prove
 (`!x. &0 < (--x) <=> x < &0`,
  ("@binding:real.ml:172:4:REAL_NEG_GT0:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) =
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_LE0 = Miz3_inline.prove
 (`!x. (--x) <= &0 <=> &0 <= x`,
  ("@binding:real.ml:176:4:REAL_NEG_LE0:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_of_num:num->real)0) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_GE0 = Miz3_inline.prove
 (`!x. &0 <= (--x) <=> x <= &0`,
  ("@binding:real.ml:180:4:REAL_NEG_GE0:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) =
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_TOTAL = Miz3_inline.prove
 (`!x y. (x = y) \/ x < y \/ y < x`,
  ("@binding:real.ml:184:4:REAL_LT_TOTAL:0", {miz|!(x:real) (y:real).
    (x:real) = (y:real) \/
    (real_lt:real->real->bool) (x:real) (y:real) \/
    (real_lt:real->real->bool) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_NEGTOTAL = Miz3_inline.prove
 (`!x. (x = &0) \/ (&0 < x) \/ (&0 < --x)`,
  ("@binding:real.ml:188:4:REAL_LT_NEGTOTAL:0", {miz|!(x:real).
    (x:real) = (real_of_num:num->real)0 \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_01 = Miz3_inline.prove
 (`&0 <= &1`,
  ("@binding:real.ml:192:4:REAL_LE_01:0", {miz|(real_le:real->real->bool) ((real_of_num:num->real)0)
((real_of_num:num->real)1) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_01 = Miz3_inline.prove
 (`&0 < &1`,
  ("@binding:real.ml:196:4:REAL_LT_01:0", {miz|(real_lt:real->real->bool) ((real_of_num:num->real)0)
((real_of_num:num->real)1) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_LADD = Miz3_inline.prove
 (`!x y z. (x + y) <= (x + z) <=> y <= z`,
  ("@binding:real.ml:200:4:REAL_LE_LADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) (y:real))
    ((real_add:real->real->real) (x:real) (z:real)) =
    (real_le:real->real->bool) (y:real) (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_RADD = Miz3_inline.prove
 (`!x y z. (x + z) <= (y + z) <=> x <= y`,
  ("@binding:real.ml:204:4:REAL_LE_RADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) (z:real))
    ((real_add:real->real->real) (y:real) (z:real)) =
    (real_le:real->real->bool) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADD2 = Miz3_inline.prove
 (`!w x y z. w < x /\ y < z ==> (w + y) < (x + z)`,
  ("@binding:real.ml:208:4:REAL_LT_ADD2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (w:real) (x:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real) (w:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_ADD2 = Miz3_inline.prove
 (`!w x y z. w <= x /\ y <= z ==> (w + y) <= (x + z)`,
  ("@binding:real.ml:212:4:REAL_LE_ADD2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real) (w:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_LNEG = Miz3_inline.prove
 (`!x y. --x < y <=> &0 < x + y`,
  ("@binding:real.ml:216:4:REAL_LT_LNEG:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
    (y:real) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real) (y:real)) [1] by REWRITE_TAC [real_lt; REAL_LE_RNEG; REAL_ADD_AC];
|miz}));;

let REAL_LT_RNEG = Miz3_inline.prove
 (`!x y. x < --y <=> x + y < &0`,
  ("@binding:real.ml:220:4:REAL_LT_RNEG:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real)
    ((real_neg:real->real) (y:real)) =
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)0) [1] by REWRITE_TAC [real_lt; REAL_LE_LNEG; REAL_ADD_AC];
|miz}));;

let REAL_LT_ADDNEG = Miz3_inline.prove
 (`!x y z. y < (x + (--z)) <=> (y + z) < x`,
  ("@binding:real.ml:224:4:REAL_LT_ADDNEG:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (y:real)
    ((real_add:real->real->real) (x:real)
    ((real_neg:real->real) (z:real))) =
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (y:real) (z:real))
    (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADDNEG2 = Miz3_inline.prove
 (`!x y z. (x + (--y)) < z <=> x < (z + y)`,
  ("@binding:real.ml:228:4:REAL_LT_ADDNEG2:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real)
    ((real_neg:real->real) (y:real)))
    (z:real) =
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADD1 = Miz3_inline.prove
 (`!x y. x <= y ==> x < (y + &1)`,
  ("@binding:real.ml:232:4:REAL_LT_ADD1:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) (y:real)
        ((real_of_num:num->real)1)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_ADD = Miz3_inline.prove
 (`!x y. (x - y) + y = x`,
  ("@binding:real.ml:236:4:REAL_SUB_ADD:0", {miz|!(x:real) (y:real).
    (real_add:real->real->real)
    ((real_sub:real->real->real) (x:real) (y:real))
    (y:real) =
    (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_ADD2 = Miz3_inline.prove
 (`!x y. y + (x - y) = x`,
  ("@binding:real.ml:240:4:REAL_SUB_ADD2:0", {miz|!(x:real) (y:real).
    (real_add:real->real->real) (y:real)
    ((real_sub:real->real->real) (x:real) (y:real)) =
    (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_REFL = Miz3_inline.prove
 (`!x. x - x = &0`,
  ("@binding:real.ml:244:4:REAL_SUB_REFL:0", {miz|!(x:real).
    (real_sub:real->real->real) (x:real) (x:real) =
    (real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_DOUBLE = Miz3_inline.prove
 (`!x. &0 <= x + x <=> &0 <= x`,
  ("@binding:real.ml:248:4:REAL_LE_DOUBLE:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_NEGL = Miz3_inline.prove
 (`!x. (--x <= x) <=> (&0 <= x)`,
  ("@binding:real.ml:252:4:REAL_LE_NEGL:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    (x:real) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_NEGR = Miz3_inline.prove
 (`!x. (x <= --x) <=> (x <= &0)`,
  ("@binding:real.ml:256:4:REAL_LE_NEGR:0", {miz|!(x:real).
    (real_le:real->real->bool) (x:real)
    ((real_neg:real->real) (x:real)) =
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_EQ_0 = Miz3_inline.prove
 (`!x. (--x = &0) <=> (x = &0)`,
  ("@binding:real.ml:260:4:REAL_NEG_EQ_0:0", {miz|!(x:real).
    ((real_neg:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ADD_SUB = Miz3_inline.prove
 (`!x y. (x + y) - x = y`,
  ("@binding:real.ml:264:4:REAL_ADD_SUB:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real)
    ((real_add:real->real->real) (x:real) (y:real))
    (x:real) =
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_EQ = Miz3_inline.prove
 (`!x y. (--x = y) <=> (x = --y)`,
  ("@binding:real.ml:268:4:REAL_NEG_EQ:0", {miz|!(x:real) (y:real).
    ((real_neg:real->real) (x:real) = (y:real)) =
    (x:real) =
    (real_neg:real->real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_NEG_MINUS1 = Miz3_inline.prove
 (`!x. --x = (--(&1)) * x`,
  ("@binding:real.ml:272:4:REAL_NEG_MINUS1:0", {miz|!(x:real).
    (real_neg:real->real) (x:real) =
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_IMP_NE = Miz3_inline.prove
 (`!x y. x < y ==> ~(x = y)`,
  ("@binding:real.ml:276:4:REAL_LT_IMP_NE:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> ~((x:real) = (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_ADDR = Miz3_inline.prove
 (`!x y. x <= x + y <=> &0 <= y`,
  ("@binding:real.ml:280:4:REAL_LE_ADDR:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_ADDL = Miz3_inline.prove
 (`!x y. y <= x + y <=> &0 <= x`,
  ("@binding:real.ml:284:4:REAL_LE_ADDL:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (y:real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADDR = Miz3_inline.prove
 (`!x y. x < x + y <=> &0 < y`,
  ("@binding:real.ml:288:4:REAL_LT_ADDR:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADDL = Miz3_inline.prove
 (`!x y. y < x + y <=> &0 < x`,
  ("@binding:real.ml:292:4:REAL_LT_ADDL:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (y:real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_SUB = Miz3_inline.prove
 (`!x y. (x - y) - x = --y`,
  ("@binding:real.ml:296:4:REAL_SUB_SUB:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real)
    ((real_sub:real->real->real) (x:real) (y:real))
    (x:real) =
    (real_neg:real->real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_ADD_SUB = Miz3_inline.prove
 (`!x y z. (x + y) < z <=> x < (z - y)`,
  ("@binding:real.ml:300:4:REAL_LT_ADD_SUB:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) (y:real))
    (z:real) =
    (real_lt:real->real->bool) (x:real)
    ((real_sub:real->real->real) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_SUB_RADD = Miz3_inline.prove
 (`!x y z. (x - y) < z <=> x < z + y`,
  ("@binding:real.ml:304:4:REAL_LT_SUB_RADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (x:real) (y:real))
    (z:real) =
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_SUB_LADD = Miz3_inline.prove
 (`!x y z. x < (y - z) <=> (x + z) < y`,
  ("@binding:real.ml:308:4:REAL_LT_SUB_LADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) (z:real)) =
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) (z:real))
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_SUB_LADD = Miz3_inline.prove
 (`!x y z. x <= (y - z) <=> (x + z) <= y`,
  ("@binding:real.ml:312:4:REAL_LE_SUB_LADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) (z:real)) =
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) (z:real))
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_SUB_RADD = Miz3_inline.prove
 (`!x y z. (x - y) <= z <=> x <= z + y`,
  ("@binding:real.ml:316:4:REAL_LE_SUB_RADD:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_sub:real->real->real) (x:real) (y:real))
    (z:real) =
    (real_le:real->real->bool) (x:real)
    ((real_add:real->real->real) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ADD2_SUB2 = Miz3_inline.prove
 (`!a b c d. (a + b) - (c + d) = (a - c) + (b - d)`,
  ("@binding:real.ml:320:4:REAL_ADD2_SUB2:0", {miz|!(a:real) (b:real) (c:real) (d:real).
    (real_sub:real->real->real)
    ((real_add:real->real->real) (a:real) (b:real))
    ((real_add:real->real->real) (c:real) (d:real)) =
    (real_add:real->real->real)
    ((real_sub:real->real->real) (a:real) (c:real))
    ((real_sub:real->real->real) (b:real) (d:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_LZERO = Miz3_inline.prove
 (`!x. &0 - x = --x`,
  ("@binding:real.ml:324:4:REAL_SUB_LZERO:0", {miz|!(x:real).
    (real_sub:real->real->real) ((real_of_num:num->real)0) (x:real) =
    (real_neg:real->real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_RZERO = Miz3_inline.prove
 (`!x. x - &0 = x`,
  ("@binding:real.ml:328:4:REAL_SUB_RZERO:0", {miz|!(x:real).
    (real_sub:real->real->real) (x:real) ((real_of_num:num->real)0) =
    (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LET_ADD2 = Miz3_inline.prove
 (`!w x y z. w <= x /\ y < z ==> (w + y) < (x + z)`,
  ("@binding:real.ml:332:4:REAL_LET_ADD2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) (w:real) (x:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real) (w:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LTE_ADD2 = Miz3_inline.prove
 (`!w x y z. w < x /\ y <= z ==> w + y < x + z`,
  ("@binding:real.ml:336:4:REAL_LTE_ADD2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real) (w:real) (y:real))
        ((real_add:real->real->real) (x:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_LNEG = Miz3_inline.prove
 (`!x y. (--x) - y = --(x + y)`,
  ("@binding:real.ml:340:4:REAL_SUB_LNEG:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real) ((real_neg:real->real) (x:real))
    (y:real) =
    (real_neg:real->real)
    ((real_add:real->real->real) (x:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_RNEG = Miz3_inline.prove
 (`!x y. x - (--y) = x + y`,
  ("@binding:real.ml:344:4:REAL_SUB_RNEG:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real) (x:real)
    ((real_neg:real->real) (y:real)) =
    (real_add:real->real->real) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_NEG2 = Miz3_inline.prove
 (`!x y. (--x) - (--y) = y - x`,
  ("@binding:real.ml:348:4:REAL_SUB_NEG2:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) =
    (real_sub:real->real->real) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_TRIANGLE = Miz3_inline.prove
 (`!a b c. (a - b) + (b - c) = a - c`,
  ("@binding:real.ml:352:4:REAL_SUB_TRIANGLE:0", {miz|!(a:real) (b:real) (c:real).
    (real_add:real->real->real)
    ((real_sub:real->real->real) (a:real) (b:real))
    ((real_sub:real->real->real) (b:real) (c:real)) =
    (real_sub:real->real->real) (a:real) (c:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_EQ_SUB_LADD = Miz3_inline.prove
 (`!x y z. (x = y - z) <=> (x + z = y)`,
  ("@binding:real.ml:356:4:REAL_EQ_SUB_LADD:0", {miz|!(x:real) (y:real) (z:real).
    ((x:real) = (real_sub:real->real->real) (y:real) (z:real)) =
    (real_add:real->real->real) (x:real) (z:real) =
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_EQ_SUB_RADD = Miz3_inline.prove
 (`!x y z. (x - y = z) <=> (x = z + y)`,
  ("@binding:real.ml:360:4:REAL_EQ_SUB_RADD:0", {miz|!(x:real) (y:real) (z:real).
    ((real_sub:real->real->real) (x:real) (y:real) = (z:real)) =
    (x:real) =
    (real_add:real->real->real) (z:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_SUB2 = Miz3_inline.prove
 (`!x y. x - (x - y) = y`,
  ("@binding:real.ml:364:4:REAL_SUB_SUB2:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real) (x:real)
    ((real_sub:real->real->real) (x:real) (y:real)) =
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ADD_SUB2 = Miz3_inline.prove
 (`!x y. x - (x + y) = --y`,
  ("@binding:real.ml:368:4:REAL_ADD_SUB2:0", {miz|!(x:real) (y:real).
    (real_sub:real->real->real) (x:real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_neg:real->real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_EQ_IMP_LE = Miz3_inline.prove
 (`!x y. (x = y) ==> x <= y`,
  ("@binding:real.ml:372:4:REAL_EQ_IMP_LE:0", {miz|!(x:real) (y:real).
    (x:real) = (y:real)
    ==> (real_le:real->real->bool) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_IMP_NZ = Miz3_inline.prove
 (`!x. &0 < x ==> ~(x = &0)`,
  ("@binding:real.ml:376:4:REAL_LT_IMP_NZ:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_DIFFSQ = Miz3_inline.prove
 (`!x y. (x + y) * (x - y) = (x * x) - (y * y)`,
  ("@binding:real.ml:380:4:REAL_DIFFSQ:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real)
    ((real_add:real->real->real) (x:real) (y:real))
    ((real_sub:real->real->real) (x:real) (y:real)) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) (x:real) (x:real))
    ((real_mul:real->real->real) (y:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_EQ_NEG2 = Miz3_inline.prove
 (`!x y. (--x = --y) <=> (x = y)`,
  ("@binding:real.ml:384:4:REAL_EQ_NEG2:0", {miz|!(x:real) (y:real).
    ((real_neg:real->real) (x:real) = (real_neg:real->real) (y:real)) =
    (x:real) =
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_NEG2 = Miz3_inline.prove
 (`!x y. --x < --y <=> y < x`,
  ("@binding:real.ml:388:4:REAL_LT_NEG2:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) =
    (real_lt:real->real->bool) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_LDISTRIB = Miz3_inline.prove
 (`!x y z. x * (y - z) = x * y - x * z`,
  ("@binding:real.ml:392:4:REAL_SUB_LDISTRIB:0", {miz|!(x:real) (y:real) (z:real).
    (real_mul:real->real->real) (x:real)
    ((real_sub:real->real->real) (y:real) (z:real)) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_RDISTRIB = Miz3_inline.prove
 (`!x y z. (x - y) * z = x * z - y * z`,
  ("@binding:real.ml:396:4:REAL_SUB_RDISTRIB:0", {miz|!(x:real) (y:real) (z:real).
    (real_mul:real->real->real)
    ((real_sub:real->real->real) (x:real) (y:real))
    (z:real) =
    (real_sub:real->real->real)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Theorems about "abs".                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_ABS_ZERO = Miz3_inline.prove
 (`!x. (abs(x) = &0) <=> (x = &0)`,
  ("@binding:real.ml:404:4:REAL_ABS_ZERO:0", {miz|!(x:real).
    ((real_abs:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_0 = Miz3_inline.prove
 (`abs(&0) = &0`,
  ("@binding:real.ml:408:4:REAL_ABS_0:0", {miz|(real_abs:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_1 = Miz3_inline.prove
 (`abs(&1) = &1`,
  ("@binding:real.ml:412:4:REAL_ABS_1:0", {miz|(real_abs:real->real) ((real_of_num:num->real)1) =
(real_of_num:num->real)1 [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_TRIANGLE = Miz3_inline.prove
 (`!x y. abs(x + y) <= abs(x) + abs(y)`,
  ("@binding:real.ml:416:4:REAL_ABS_TRIANGLE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_add:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real))) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_TRIANGLE_LE = Miz3_inline.prove
 (`!x y z.abs(x) + abs(y - x) <= z ==> abs(y) <= z`,
  ("@binding:real.ml:420:4:REAL_ABS_TRIANGLE_LE:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (x:real))))
    (z:real)
    ==> (real_le:real->real->bool) ((real_abs:real->real) (y:real))
        (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_TRIANGLE_LT = Miz3_inline.prove
 (`!x y z.abs(x) + abs(y - x) < z ==> abs(y) < z`,
  ("@binding:real.ml:424:4:REAL_ABS_TRIANGLE_LT:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (x:real))))
    (z:real)
    ==> (real_lt:real->real->bool) ((real_abs:real->real) (y:real))
        (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_POS = Miz3_inline.prove
 (`!x. &0 <= abs(x)`,
  ("@binding:real.ml:428:4:REAL_ABS_POS:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_SUB = Miz3_inline.prove
 (`!x y. abs(x - y) = abs(y - x)`,
  ("@binding:real.ml:432:4:REAL_ABS_SUB:0", {miz|!(x:real) (y:real).
    (real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)) =
    (real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_NZ = Miz3_inline.prove
 (`!x. ~(x = &0) <=> &0 < abs(x)`,
  ("@binding:real.ml:436:4:REAL_ABS_NZ:0", {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_ABS = Miz3_inline.prove
 (`!x. abs(abs(x)) = abs(x)`,
  ("@binding:real.ml:440:4:REAL_ABS_ABS:0", {miz|!(x:real).
    (real_abs:real->real) ((real_abs:real->real) (x:real)) =
    (real_abs:real->real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_LE = Miz3_inline.prove
 (`!x. x <= abs(x)`,
  ("@binding:real.ml:444:4:REAL_ABS_LE:0", {miz|!(x:real).
    (real_le:real->real->bool) (x:real)
    ((real_abs:real->real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_REFL = Miz3_inline.prove
 (`!x. (abs(x) = x) <=> &0 <= x`,
  ("@binding:real.ml:448:4:REAL_ABS_REFL:0", {miz|!(x:real).
    ((real_abs:real->real) (x:real) = (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_BETWEEN = Miz3_inline.prove
 (`!x y d. &0 < d /\ ((x - d) < y) /\ (y < (x + d)) <=> abs(y - x) < d`,
  ("@binding:real.ml:452:4:REAL_ABS_BETWEEN:0", {miz|!(x:real) (y:real) (d:real).
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
     (real_lt:real->real->bool)
     ((real_sub:real->real->real) (x:real) (d:real))
     (y:real) /\
     (real_lt:real->real->bool) (y:real)
     ((real_add:real->real->real) (x:real) (d:real))) =
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (x:real)))
    (d:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_BOUND = Miz3_inline.prove
 (`!x y d. abs(x - y) < d ==> y < (x + d)`,
  ("@binding:real.ml:456:4:REAL_ABS_BOUND:0", {miz|!(x:real) (y:real) (d:real).
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    (d:real)
    ==> (real_lt:real->real->bool) (y:real)
        ((real_add:real->real->real) (x:real) (d:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_STILLNZ = Miz3_inline.prove
 (`!x y. abs(x - y) < abs(y) ==> ~(x = &0)`,
  ("@binding:real.ml:460:4:REAL_ABS_STILLNZ:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    ((real_abs:real->real) (y:real))
    ==> ~((x:real) = (real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_CASES = Miz3_inline.prove
 (`!x. (x = &0) \/ &0 < abs(x)`,
  ("@binding:real.ml:464:4:REAL_ABS_CASES:0", {miz|!(x:real).
    (x:real) = (real_of_num:num->real)0 \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_BETWEEN1 = Miz3_inline.prove
 (`!x y z. x < z /\ (abs(y - x)) < (z - x) ==> y < z`,
  ("@binding:real.ml:468:4:REAL_ABS_BETWEEN1:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (x:real) (z:real) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (x:real)))
    ((real_sub:real->real->real) (z:real) (x:real))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_SIGN = Miz3_inline.prove
 (`!x y. abs(x - y) < y ==> &0 < x`,
  ("@binding:real.ml:472:4:REAL_ABS_SIGN:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_SIGN2 = Miz3_inline.prove
 (`!x y. abs(x - y) < --y ==> x < &0`,
  ("@binding:real.ml:476:4:REAL_ABS_SIGN2:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_CIRCLE = Miz3_inline.prove
 (`!x y h. abs(h) < (abs(y) - abs(x)) ==> abs(x + h) < abs(y)`,
  ("@binding:real.ml:480:4:REAL_ABS_CIRCLE:0", {miz|!(x:real) (y:real) (h:real).
    (real_lt:real->real->bool) ((real_abs:real->real) (h:real))
    ((real_sub:real->real->real) ((real_abs:real->real) (y:real))
    ((real_abs:real->real) (x:real)))
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real) (x:real) (h:real)))
        ((real_abs:real->real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_SUB_ABS = Miz3_inline.prove
 (`!x y. (abs(x) - abs(y)) <= abs(x - y)`,
  ("@binding:real.ml:484:4:REAL_SUB_ABS:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_sub:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_SUB_ABS = Miz3_inline.prove
 (`!x y. abs(abs(x) - abs(y)) <= abs(x - y)`,
  ("@binding:real.ml:488:4:REAL_ABS_SUB_ABS:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_BETWEEN2 = Miz3_inline.prove
 (`!x0 x y0 y. x0 < y0 /\ &2 * abs(x - x0) < (y0 - x0) /\
                          &2 * abs(y - y0) < (y0 - x0)
        ==> x < y`,
  ("@binding:real.ml:492:4:REAL_ABS_BETWEEN2:0", {miz|!(x0:real) (x:real) (y0:real) (y:real).
    (real_lt:real->real->bool) (x0:real) (y0:real) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (x0:real))))
    ((real_sub:real->real->real) (y0:real) (x0:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (y0:real))))
    ((real_sub:real->real->real) (y0:real) (x0:real))
    ==> (real_lt:real->real->bool) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_ABS_BOUNDS = Miz3_inline.prove
 (`!x k. abs(x) <= k <=> --k <= x /\ x <= k`,
  ("@binding:real.ml:498:4:REAL_ABS_BOUNDS:0", {miz|!(x:real) (k:real).
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    (k:real) =
    ((real_le:real->real->bool) ((real_neg:real->real) (k:real))
     (x:real) /\
     (real_le:real->real->bool) (x:real) (k:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_BOUNDS_LE = Miz3_inline.prove
 (`!x k. --k <= x /\ x <= k <=> abs(x) <= k`,
  ("@binding:real.ml:502:4:REAL_BOUNDS_LE:0", {miz|!(x:real) (k:real).
    ((real_le:real->real->bool) ((real_neg:real->real) (k:real))
     (x:real) /\
     (real_le:real->real->bool) (x:real) (k:real)) =
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    (k:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_BOUNDS_LT = Miz3_inline.prove
 (`!x k. --k < x /\ x < k <=> abs(x) < k`,
  ("@binding:real.ml:506:4:REAL_BOUNDS_LT:0", {miz|!(x:real) (k:real).
    ((real_lt:real->real->bool) ((real_neg:real->real) (k:real))
     (x:real) /\
     (real_lt:real->real->bool) (x:real) (k:real)) =
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    (k:real) [1] by REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Theorems about max and min.                                               *)
(* ------------------------------------------------------------------------- *)

let REAL_MIN_MAX = Miz3_inline.prove
 (`!x y. min x y = --(max (--x) (--y))`,
  ("@binding:real.ml:514:4:REAL_MIN_MAX:0", {miz|!(x:real) (y:real).
    (real_min:real->real->real) (x:real) (y:real) =
    (real_neg:real->real)
    ((real_max:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real))) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_MIN = Miz3_inline.prove
 (`!x y. max x y = --(min (--x) (--y))`,
  ("@binding:real.ml:518:4:REAL_MAX_MIN:0", {miz|!(x:real) (y:real).
    (real_max:real->real->real) (x:real) (y:real) =
    (real_neg:real->real)
    ((real_min:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real))) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_MAX = Miz3_inline.prove
 (`!x y. x <= max x y /\ y <= max x y`,
  ("@binding:real.ml:522:4:REAL_MAX_MAX:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real)
    ((real_max:real->real->real) (x:real) (y:real)) /\
    (real_le:real->real->bool) (y:real)
    ((real_max:real->real->real) (x:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_MIN = Miz3_inline.prove
 (`!x y. min x y <= x /\ min x y <= y`,
  ("@binding:real.ml:526:4:REAL_MIN_MIN:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_min:real->real->real) (x:real) (y:real))
    (x:real) /\
    (real_le:real->real->bool)
    ((real_min:real->real->real) (x:real) (y:real))
    (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_SYM = Miz3_inline.prove
 (`!x y. max x y = max y x`,
  ("@binding:real.ml:530:4:REAL_MAX_SYM:0", {miz|!(x:real) (y:real).
    (real_max:real->real->real) (x:real) (y:real) =
    (real_max:real->real->real) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_SYM = Miz3_inline.prove
 (`!x y. min x y = min y x`,
  ("@binding:real.ml:534:4:REAL_MIN_SYM:0", {miz|!(x:real) (y:real).
    (real_min:real->real->real) (x:real) (y:real) =
    (real_min:real->real->real) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_MAX = Miz3_inline.prove
 (`!x y z. z <= max x y <=> z <= x \/ z <= y`,
  ("@binding:real.ml:538:4:REAL_LE_MAX:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (z:real)
    ((real_max:real->real->real) (x:real) (y:real)) =
    ((real_le:real->real->bool) (z:real) (x:real) \/
     (real_le:real->real->bool) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LE_MIN = Miz3_inline.prove
 (`!x y z. z <= min x y <=> z <= x /\ z <= y`,
  ("@binding:real.ml:542:4:REAL_LE_MIN:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (z:real)
    ((real_min:real->real->real) (x:real) (y:real)) =
    ((real_le:real->real->bool) (z:real) (x:real) /\
     (real_le:real->real->bool) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_MAX = Miz3_inline.prove
 (`!x y z. z < max x y <=> z < x \/ z < y`,
  ("@binding:real.ml:546:4:REAL_LT_MAX:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (z:real)
    ((real_max:real->real->real) (x:real) (y:real)) =
    ((real_lt:real->real->bool) (z:real) (x:real) \/
     (real_lt:real->real->bool) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_LT_MIN = Miz3_inline.prove
 (`!x y z. z < min x y <=> z < x /\ z < y`,
  ("@binding:real.ml:550:4:REAL_LT_MIN:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (z:real)
    ((real_min:real->real->real) (x:real) (y:real)) =
    ((real_lt:real->real->bool) (z:real) (x:real) /\
     (real_lt:real->real->bool) (z:real) (y:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_LE = Miz3_inline.prove
 (`!x y z. max x y <= z <=> x <= z /\ y <= z`,
  ("@binding:real.ml:554:4:REAL_MAX_LE:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_max:real->real->real) (x:real) (y:real))
    (z:real) =
    ((real_le:real->real->bool) (x:real) (z:real) /\
     (real_le:real->real->bool) (y:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_LE = Miz3_inline.prove
 (`!x y z. min x y <= z <=> x <= z \/ y <= z`,
  ("@binding:real.ml:558:4:REAL_MIN_LE:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool)
    ((real_min:real->real->real) (x:real) (y:real))
    (z:real) =
    ((real_le:real->real->bool) (x:real) (z:real) \/
     (real_le:real->real->bool) (y:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_LT = Miz3_inline.prove
 (`!x y z. max x y < z <=> x < z /\ y < z`,
  ("@binding:real.ml:562:4:REAL_MAX_LT:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_max:real->real->real) (x:real) (y:real))
    (z:real) =
    ((real_lt:real->real->bool) (x:real) (z:real) /\
     (real_lt:real->real->bool) (y:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_LT = Miz3_inline.prove
 (`!x y z. min x y < z <=> x < z \/ y < z`,
  ("@binding:real.ml:566:4:REAL_MIN_LT:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool)
    ((real_min:real->real->real) (x:real) (y:real))
    (z:real) =
    ((real_lt:real->real->bool) (x:real) (z:real) \/
     (real_lt:real->real->bool) (y:real) (z:real)) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_ASSOC = Miz3_inline.prove
 (`!x y z. max x (max y z) = max (max x y) z`,
  ("@binding:real.ml:570:4:REAL_MAX_ASSOC:0", {miz|!(x:real) (y:real) (z:real).
    (real_max:real->real->real) (x:real)
    ((real_max:real->real->real) (y:real) (z:real)) =
    (real_max:real->real->real)
    ((real_max:real->real->real) (x:real) (y:real))
    (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_ASSOC = Miz3_inline.prove
 (`!x y z. min x (min y z) = min (min x y) z`,
  ("@binding:real.ml:574:4:REAL_MIN_ASSOC:0", {miz|!(x:real) (y:real) (z:real).
    (real_min:real->real->real) (x:real)
    ((real_min:real->real->real) (y:real) (z:real)) =
    (real_min:real->real->real)
    ((real_min:real->real->real) (x:real) (y:real))
    (z:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MAX_ACI = Miz3_inline.prove
 (`(max x y = max y x) /\
   (max (max x y) z = max x (max y z)) /\
   (max x (max y z) = max y (max x z)) /\
   (max x x = x) /\
   (max x (max x y) = max x y)`,
  ("@binding:real.ml:578:4:REAL_MAX_ACI:0", {miz|parameter z x y be real;
(real_max:real->real->real) (x:real) (y:real) =
(real_max:real->real->real) (y:real) (x:real) /\
(real_max:real->real->real)
((real_max:real->real->real) (x:real) (y:real))
(z:real) =
(real_max:real->real->real) (x:real)
((real_max:real->real->real) (y:real) (z:real)) /\
(real_max:real->real->real) (x:real)
((real_max:real->real->real) (y:real) (z:real)) =
(real_max:real->real->real) (y:real)
((real_max:real->real->real) (x:real) (z:real)) /\
(real_max:real->real->real) (x:real) (x:real) = (x:real) /\
(real_max:real->real->real) (x:real)
((real_max:real->real->real) (x:real) (y:real)) =
(real_max:real->real->real) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_MIN_ACI = Miz3_inline.prove
 (`(min x y = min y x) /\
   (min (min x y) z = min x (min y z)) /\
   (min x (min y z) = min y (min x z)) /\
   (min x x = x) /\
   (min x (min x y) = min x y)`,
  ("@binding:real.ml:586:4:REAL_MIN_ACI:0", {miz|parameter z x y be real;
(real_min:real->real->real) (x:real) (y:real) =
(real_min:real->real->real) (y:real) (x:real) /\
(real_min:real->real->real)
((real_min:real->real->real) (x:real) (y:real))
(z:real) =
(real_min:real->real->real) (x:real)
((real_min:real->real->real) (y:real) (z:real)) /\
(real_min:real->real->real) (x:real)
((real_min:real->real->real) (y:real) (z:real)) =
(real_min:real->real->real) (y:real)
((real_min:real->real->real) (x:real) (z:real)) /\
(real_min:real->real->real) (x:real) (x:real) = (x:real) /\
(real_min:real->real->real) (x:real)
((real_min:real->real->real) (x:real) (y:real)) =
(real_min:real->real->real) (x:real) (y:real) [1] by REAL_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* To simplify backchaining, just as in the natural number case.             *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_IMP =
  let pth = PURE_ONCE_REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS in
  fun th -> GEN_ALL(MATCH_MP pth (SPEC_ALL th));;

let REAL_LET_IMP =
  let pth = PURE_ONCE_REWRITE_RULE[IMP_CONJ] REAL_LET_TRANS in
  fun th -> GEN_ALL(MATCH_MP pth (SPEC_ALL th));;

(* ------------------------------------------------------------------------- *)
(* Now a bit of nonlinear stuff.                                             *)
(* ------------------------------------------------------------------------- *)

let REAL_ABS_MUL = Miz3_inline.prove
 (`!x y. abs(x * y) = abs(x) * abs(y)`,
  ("@binding:real.ml:610:4:REAL_ABS_MUL:0", {miz|!(x:real) (y:real).
    (real_abs:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [1]
proof
  let x y be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_abs:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_abs:real->real) (x:real))
      ((real_abs:real->real) (y:real)) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real) ((real_abs:real->real) (x:real))
        ((real_abs:real->real) (y:real)) [4]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [5];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real) ((real_abs:real->real) (x:real))
          ((real_abs:real->real) (y:real)) [6]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_mul:real->real->real) (x:real) (y:real)) [7];
        (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real) ((real_abs:real->real) (x:real))
        ((real_abs:real->real) (y:real)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [real_abs; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),3,5,7;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,5,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST
  ((o) ((o) ((o) MP_TAC (MATCH_MP REAL_LE_MUL)) (end_itlist CONJ)) rev)),3,5,6;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real) ((real_abs:real->real) (x:real))
        ((real_abs:real->real) ((real_neg:real->real) (y:real))) [9]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [10];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real) ((real_abs:real->real) (x:real))
          ((real_abs:real->real) ((real_neg:real->real) (y:real))) [11]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_neg:real->real)
               ((real_mul:real->real->real) (x:real) (y:real))) [12];
        (real_abs:real->real)
        ((real_neg:real->real)
        ((real_mul:real->real->real) (x:real) (y:real))) =
        (real_mul:real->real->real) ((real_abs:real->real) (x:real))
        ((real_abs:real->real) ((real_neg:real->real) (y:real))) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [real_abs; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),3,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ABS_NEG]),3,10,12,13;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real)
      ((real_neg:real->real) (y:real)))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real) ((real_abs:real->real) (x:real))
          ((real_abs:real->real) ((real_neg:real->real) (y:real))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),3,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST
  ((o) ((o) ((o) MP_TAC (MATCH_MP REAL_LE_MUL)) (end_itlist CONJ)) rev)),3,10,14;
    (real_abs:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (thenl_ (DISJ_CASES_TAC (SPEC (parse_term "y:real") REAL_LE_NEGTOTAL))
  [ALL_TAC; GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_ABS_NEG]]),3,4,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,15;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (x:real))
  ==> (real_abs:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_abs:real->real) (x:real))
      ((real_abs:real->real) (y:real)) [16]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real) (x:real)) [17];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real)
        ((real_abs:real->real) ((real_neg:real->real) (x:real)))
        ((real_abs:real->real) (y:real)) [18]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [19];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real)
          ((real_abs:real->real) ((real_neg:real->real) (x:real)))
          ((real_abs:real->real) (y:real)) [20]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_neg:real->real)
               ((real_mul:real->real->real) (x:real) (y:real))) [21];
        (real_abs:real->real)
        ((real_neg:real->real)
        ((real_mul:real->real->real) (x:real) (y:real))) =
        (real_mul:real->real->real)
        ((real_abs:real->real) ((real_neg:real->real) (x:real)))
        ((real_abs:real->real) (y:real)) [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [real_abs; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),17,19,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ABS_NEG]),17,19,21,22;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
      (y:real))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real)
          ((real_abs:real->real) ((real_neg:real->real) (x:real)))
          ((real_abs:real->real) (y:real)) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),17,19,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST
  ((o) ((o) ((o) MP_TAC (MATCH_MP REAL_LE_MUL)) (end_itlist CONJ)) rev)),17,19,23;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real)
        ((real_abs:real->real) ((real_neg:real->real) (x:real)))
        ((real_abs:real->real) ((real_neg:real->real) (y:real))) [24]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [25];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real)
          ((real_abs:real->real) ((real_neg:real->real) (x:real)))
          ((real_abs:real->real) ((real_neg:real->real) (y:real))) [26]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_mul:real->real->real) (x:real) (y:real)) [27];
        (real_abs:real->real)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        (real_mul:real->real->real)
        ((real_abs:real->real) ((real_neg:real->real) (x:real)))
        ((real_abs:real->real) ((real_neg:real->real) (y:real))) [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [real_abs; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),17,25,27;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),17,25,27,28;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
      ((real_neg:real->real) (y:real)))
      ==> (real_abs:real->real)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          (real_mul:real->real->real)
          ((real_abs:real->real) ((real_neg:real->real) (x:real)))
          ((real_abs:real->real) ((real_neg:real->real) (y:real))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),17,25,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST
  ((o) ((o) ((o) MP_TAC (MATCH_MP REAL_LE_MUL)) (end_itlist CONJ)) rev)),17,25,29;
    (real_abs:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real)
    ((real_abs:real->real) ((real_neg:real->real) (x:real)))
    ((real_abs:real->real) (y:real)) [30]
      by MIZ3_HOL_BRANCHES [""] 2 (thenl_ (DISJ_CASES_TAC (SPEC (parse_term "y:real") REAL_LE_NEGTOTAL))
  [ALL_TAC; GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_ABS_NEG]]),17,18,24;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [GSYM REAL_ABS_NEG]),17,30;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "x:real") REAL_LE_NEGTOTAL)),2,16;
|miz}));;

let REAL_POW_LE = Miz3_inline.prove
 (`!x n. &0 <= x ==> &0 <= x pow n`,
  ("@binding:real.ml:627:4:REAL_POW_LE:0", {miz|!(x:real) (n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let x be real;
  let n be num;
  assume (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [2];
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_pow:real->num->real) (x:real) 0) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_pow; REAL_POS]),2;
  !(n:num).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) [4]
  proof
    let n be num;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((real_pow:real->num->real) (x:real) (n:num)) [5];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real)
    ((real_pow:real->num->real) (x:real) (n:num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),2,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_pow; REAL_POS]),2,5,7;
  !(n:num).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num)) [8]
    by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),2,3,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),2,8;
|miz}));;

let REAL_POW_LT = Miz3_inline.prove
 (`!x n. &0 < x ==> &0 < x pow n`,
  ("@binding:real.ml:633:4:REAL_POW_LT:0", {miz|!(x:real) (n:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let x be real;
  let n be num;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_pow:real->num->real) (x:real) 0) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_pow; REAL_LT_01]),2;
  !(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) [4]
  proof
    let n be num;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_pow:real->num->real) (x:real) (n:num)) [5];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real)
    ((real_pow:real->num->real) (x:real) (n:num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),2,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_pow; REAL_LT_01]),2,5,7;
  !(n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num)) [8]
    by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),2,3,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),2,8;
|miz}));;

let REAL_ABS_POW = Miz3_inline.prove
 (`!x n. abs(x pow n) = abs(x) pow n`,
  ("@binding:real.ml:639:4:REAL_ABS_POW:0", {miz|!(x:real) (n:num).
    (real_abs:real->real) ((real_pow:real->num->real) (x:real) (n:num)) =
    (real_pow:real->num->real) ((real_abs:real->real) (x:real)) (n:num) [1]
proof
  let x be real;
  (real_abs:real->real) ((real_pow:real->num->real) (x:real) 0) =
  (real_pow:real->num->real) ((real_abs:real->real) (x:real)) 0 [2]
    by ASM_REWRITE_TAC [real_pow; REAL_ABS_NUM; REAL_ABS_MUL];
  !(n:num).
      (real_abs:real->real)
      ((real_pow:real->num->real) (x:real) (n:num)) =
      (real_pow:real->num->real) ((real_abs:real->real) (x:real))
      (n:num)
      ==> (real_abs:real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) =
          (real_pow:real->num->real) ((real_abs:real->real) (x:real))
          ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (real_abs:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)) =
           (real_pow:real->num->real) ((real_abs:real->real) (x:real))
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_ABS_NUM; REAL_ABS_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_LE_LMUL = Miz3_inline.prove
 (`!x y z. &0 <= x /\ y <= z ==> x * y <= x * z`,
  ("@binding:real.ml:644:4:REAL_LE_LMUL:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)0)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) (z:real) (y:real))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (x:real) (z:real))
          ((real_mul:real->real->real) (x:real) (y:real))) [2]
    by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_SUB_RZERO; REAL_LE_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x <= y <=> &0 <= y - x")]),2;
|miz}));;

let REAL_LE_RMUL = Miz3_inline.prove
 (`!x y z. x <= y /\ &0 <= z ==> x * z <= y * z`,
  ("@binding:real.ml:649:4:REAL_LE_RMUL:0", {miz|!(x:real) (y:real) (z:real).
    (real_le:real->real->bool) (x:real) (y:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) [1] by MESON_TAC [REAL_MUL_SYM; REAL_LE_LMUL];
|miz}));;

let REAL_LT_LMUL = Miz3_inline.prove
 (`!x y z. &0 < x /\ y < z ==> x * y < x * z`,
  ("@binding:real.ml:653:4:REAL_LT_LMUL:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)0)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_sub:real->real->real) (z:real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (x:real) (z:real))
          ((real_mul:real->real->real) (x:real) (y:real))) [2]
    by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_SUB_RZERO; REAL_LT_MUL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x < y <=> &0 < y - x")]),2;
|miz}));;

let REAL_LT_RMUL = Miz3_inline.prove
 (`!x y z. x < y /\ &0 < z ==> x * z < y * z`,
  ("@binding:real.ml:658:4:REAL_LT_RMUL:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) [1] by MESON_TAC [REAL_MUL_SYM; REAL_LT_LMUL];
|miz}));;

let REAL_EQ_MUL_LCANCEL = Miz3_inline.prove
 (`!x y z. (x * y = x * z) <=> (x = &0) \/ (y = z)`,
  ("@binding:real.ml:662:4:REAL_EQ_MUL_LCANCEL:0", {miz|!(x:real) (y:real) (z:real).
    ((real_mul:real->real->real) (x:real) (y:real) =
     (real_mul:real->real->real) (x:real) (z:real)) =
    ((x:real) = (real_of_num:num->real)0 \/ (y:real) = (z:real)) [1]
proof
  let x y z be real;
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (x:real) (y:real))
   ((real_mul:real->real->real) (x:real) (z:real)) =
   (real_of_num:num->real)0) =
  ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)0) =
   (real_of_num:num->real)0 \/
   (real_sub:real->real->real) (y:real) (z:real) =
   (real_of_num:num->real)0) [2]
    by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_ENTIRE; REAL_SUB_RZERO];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x = y) <=> (x - y = &0)")]),2;
|miz}));;

let REAL_EQ_MUL_RCANCEL = Miz3_inline.prove
 (`!x y z. (x * z = y * z) <=> (x = y) \/ (z = &0)`,
  ("@binding:real.ml:668:4:REAL_EQ_MUL_RCANCEL:0", {miz|!(x:real) (y:real) (z:real).
    ((real_mul:real->real->real) (x:real) (z:real) =
     (real_mul:real->real->real) (y:real) (z:real)) =
    ((x:real) = (y:real) \/ (z:real) = (real_of_num:num->real)0) [1]
proof
  !(x:real) (y:real) (z:real).
      ((z:real) = (real_of_num:num->real)0 \/ (x:real) = (y:real)) =
      ((x:real) = (y:real) \/ (z:real) = (real_of_num:num->real)0) [2]
    by MESON_TAC [];
  !(x:real) (y:real) (z:real).
      ((real_mul:real->real->real) (z:real) (x:real) =
       (real_mul:real->real->real) (z:real) (y:real)) =
      ((x:real) = (y:real) \/ (z:real) = (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_EQ_MUL_LCANCEL]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),3;
|miz}));;

let REAL_MUL_LINV_UNIQ = Miz3_inline.prove
 (`!x y. (x * y = &1) ==> (inv(y) = x)`,
  ("@binding:real.ml:674:4:REAL_MUL_LINV_UNIQ:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real) (x:real) (y:real) =
    (real_of_num:num->real)1
    ==> (real_inv:real->real) (y:real) = (x:real) [1]
proof
  !(y:real) (x:real).
      (real_mul:real->real->real) (x:real) (y:real) =
      (real_of_num:num->real)1
      ==> (real_inv:real->real) (y:real) = (x:real) [2]
  proof
    let y x be real;
    (y:real) = (real_of_num:num->real)0
    ==> (real_mul:real->real->real) (x:real) (y:real) =
        (real_of_num:num->real)1
    ==> (real_inv:real->real) (y:real) = (x:real) [3]
    proof
      assume (y:real) = (real_of_num:num->real)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_OF_NUM_EQ; ARITH_EQ]),4;
    ~((y:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real) (x:real) (y:real) =
        (real_of_num:num->real)1
    ==> (real_inv:real->real) (y:real) = (x:real) [5]
    proof
      assume ~((y:real) = (real_of_num:num->real)0) [6];
      (x:real) = (real_inv:real->real) (y:real)
      ==> (real_inv:real->real) (y:real) = (x:real) [7]
        by MIZ3_HOL_CONTEXT [""] (DISCH_THEN ((o) ACCEPT_TAC SYM)),6;
      (real_mul:real->real->real) (x:real) (y:real) =
      (real_mul:real->real->real) ((real_inv:real->real) (y:real))
      (y:real)
      ==> (real_inv:real->real) (y:real) = (x:real) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_EQ_MUL_RCANCEL]),6,7;
      (real_mul:real->real->real) (x:real) (y:real) =
      (real_of_num:num->real)1
      ==> (real_inv:real->real) (y:real) = (x:real) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP REAL_MUL_LINV))),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_RZERO; REAL_OF_NUM_EQ; ARITH_EQ]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "y = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_MUL_RINV_UNIQ = Miz3_inline.prove
 (`!x y. (x * y = &1) ==> (inv(x) = y)`,
  ("@binding:real.ml:683:4:REAL_MUL_RINV_UNIQ:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real) (x:real) (y:real) =
    (real_of_num:num->real)1
    ==> (real_inv:real->real) (x:real) = (y:real) [1]
proof
  !(x:real) (y:real).
      (real_mul:real->real->real) (y:real) (x:real) =
      (real_of_num:num->real)1
      ==> (real_inv:real->real) (x:real) = (y:real) [2]
    by MATCH_ACCEPT_TAC REAL_MUL_LINV_UNIQ;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_INV_INV = Miz3_inline.prove
 (`!x. inv(inv x) = x`,
  ("@binding:real.ml:688:4:REAL_INV_INV:0", {miz|!(x:real).
    (real_inv:real->real) ((real_inv:real->real) (x:real)) = (x:real) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real) ((real_inv:real->real) (x:real)) = (x:real) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real) ((real_inv:real->real) (x:real)) = (x:real) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_LINV),5,5;
    (real_inv:real->real) ((real_inv:real->real) (x:real)) = (x:real) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_RINV_UNIQ),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_INV_0]),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
|miz}));;

let REAL_EQ_INV2 = Miz3_inline.prove
 (`!x y. inv(x) = inv(y) <=> x = y`,
  ("@binding:real.ml:696:4:REAL_EQ_INV2:0", {miz|!(x:real) (y:real).
    ((real_inv:real->real) (x:real) = (real_inv:real->real) (y:real)) =
    (x:real) =
    (y:real) [1] by MESON_TAC [REAL_INV_INV];
|miz}));;

let REAL_INV_EQ_0 = Miz3_inline.prove
 (`!x. inv(x) = &0 <=> x = &0`,
  ("@binding:real.ml:700:4:REAL_INV_EQ_0:0", {miz|!(x:real).
    ((real_inv:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1]
proof
  let x be real;
  (real_inv:real->real) (x:real) = (real_of_num:num->real)0
  ==> (x:real) = (real_of_num:num->real)0 [2]
  proof
    assume (real_inv:real->real) (x:real) = (real_of_num:num->real)0 [3];
    (real_inv:real->real) ((real_inv:real->real) (x:real)) =
    (real_inv:real->real)
    ((real_inv:real->real) ((real_of_num:num->real)0)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0]),3;
    (x:real) = (real_of_num:num->real)0 [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_INV]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_INV_0]),3,5;
  (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real) (x:real) = (real_of_num:num->real)0 [6]
  proof
    assume (x:real) = (real_of_num:num->real)0 [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0]),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
|miz}));;

let REAL_LT_INV = Miz3_inline.prove
 (`!x. &0 < x ==> &0 < inv(x)`,
  ("@binding:real.ml:705:4:REAL_LT_INV:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [1]
proof
  let x be real;
  (real_inv:real->real) (x:real) = (real_of_num:num->real)0
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) (x:real)) [2]
  proof
    assume (real_inv:real->real) (x:real) = (real_of_num:num->real)0 [3];
    (x:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) [4]
    proof
      assume (x:real) = (real_of_num:num->real)0 [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_INV_EQ_0])),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_inv:real->real) (x:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) (x:real)) [7]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_inv:real->real) (x:real)) [8];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),8;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) ((real_inv:real->real) (x:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) (x:real)) [9]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real) ((real_inv:real->real) (x:real))) [10];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [11];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) ((real_inv:real->real) (x:real))) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,11;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_neg:real->real) ((real_inv:real->real) (x:real)))
    (x:real)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),10,11,12;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0) [14]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),10;
    ~((x:real) = (real_of_num:num->real)0) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "&0 < x")),10,11,14;
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV),10,11,15;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_LT_RNEG; REAL_ADD_LID; REAL_OF_NUM_LT; ARITH]),10,11;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "inv(x) * x = &1") SUBST1_TAC),10,11,16,17;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_neg:real->real) ((real_inv:real->real) (x:real)))
    (x:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LNEG]),10,11,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < --(inv x) * x") MP_TAC),10,11,13,19;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "inv(x)") REAL_LT_NEGTOTAL)),2,7,9;
|miz}));;

let REAL_LT_INV_EQ = Miz3_inline.prove
 (`!x. &0 < inv x <=> &0 < x`,
  ("@binding:real.ml:719:4:REAL_LT_INV_EQ:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real)) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1]
proof
  let x be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_inv:real->real) (x:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) ((real_inv:real->real) (x:real))) [2]
    by REWRITE_TAC [REAL_LT_INV];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_inv:real->real) (x:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC (funpow 2 RAND_CONV) [GSYM REAL_INV_INV]),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) (x:real)) [4] by REWRITE_TAC [REAL_LT_INV];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
|miz}));;

let REAL_INV_NEG = Miz3_inline.prove
 (`!x. inv(--x) = --(inv x)`,
  ("@binding:real.ml:725:4:REAL_INV_NEG:0", {miz|!(x:real).
    (real_inv:real->real) ((real_neg:real->real) (x:real)) =
    (real_neg:real->real) ((real_inv:real->real) (x:real)) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real) ((real_neg:real->real) (x:real)) =
      (real_neg:real->real) ((real_inv:real->real) (x:real)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_NEG_0; REAL_INV_0]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real) ((real_neg:real->real) (x:real)) =
      (real_neg:real->real) ((real_inv:real->real) (x:real)) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_LINV),5,5;
    (real_mul:real->real->real)
    ((real_neg:real->real) ((real_inv:real->real) (x:real)))
    ((real_neg:real->real) (x:real)) =
    (real_of_num:num->real)1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),5,6;
    (real_inv:real->real) ((real_neg:real->real) (x:real)) =
    (real_neg:real->real) ((real_inv:real->real) (x:real)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_LINV_UNIQ),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_NEG_0; REAL_INV_0]),5,8;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
|miz}));;

let REAL_LE_INV_EQ = Miz3_inline.prove
 (`!x. &0 <= inv x <=> &0 <= x`,
  ("@binding:real.ml:733:4:REAL_LE_INV_EQ:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1]
proof
  !(x:real).
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
       (real_of_num:num->real)0 = (real_inv:real->real) (x:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
       (real_of_num:num->real)0 = (x:real)) [2]
    by MESON_TAC [REAL_INV_EQ_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LT; REAL_LT_INV_EQ; REAL_INV_EQ_0]),2;
|miz}));;

let REAL_LE_INV = Miz3_inline.prove
 (`!x. &0 <= x ==> &0 <= inv(x)`,
  ("@binding:real.ml:738:4:REAL_LE_INV:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_inv:real->real) (x:real)) [1] by REWRITE_TAC [REAL_LE_INV_EQ];
|miz}));;

let REAL_MUL_RINV = Miz3_inline.prove
 (`!x. ~(x = &0) ==> (x * inv(x) = &1)`,
  ("@binding:real.ml:742:4:REAL_MUL_RINV:0", {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real) (x:real)
        ((real_inv:real->real) (x:real)) =
        (real_of_num:num->real)1 [1]
proof
  !(x:real).
      ~((x:real) = (real_of_num:num->real)0)
      ==> (real_mul:real->real->real) ((real_inv:real->real) (x:real))
          (x:real) =
          (real_of_num:num->real)1 [2] by REWRITE_TAC [REAL_MUL_LINV];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_INV_1 = Miz3_inline.prove
 (`inv(&1) = &1`,
  ("@binding:real.ml:747:4:REAL_INV_1:0", {miz|(real_inv:real->real) ((real_of_num:num->real)1) =
(real_of_num:num->real)1 [1]
proof
  (real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)1) =
  (real_of_num:num->real)1 [2] by REWRITE_TAC [REAL_MUL_LID];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_MUL_RINV_UNIQ),2;
|miz}));;

let REAL_INV_EQ_1 = Miz3_inline.prove
 (`!x. inv(x) = &1 <=> x = &1`,
  ("@binding:real.ml:752:4:REAL_INV_EQ_1:0", {miz|!(x:real).
    ((real_inv:real->real) (x:real) = (real_of_num:num->real)1) =
    (x:real) =
    (real_of_num:num->real)1 [1] by MESON_TAC [REAL_INV_INV; REAL_INV_1];
|miz}));;

let REAL_DIV_1 = Miz3_inline.prove
 (`!x. x / &1 = x`,
  ("@binding:real.ml:756:4:REAL_DIV_1:0", {miz|!(x:real).
    (real_div:real->real->real) (x:real) ((real_of_num:num->real)1) =
    (x:real) [1] by REWRITE_TAC [real_div; REAL_INV_1; REAL_MUL_RID];
|miz}));;

let REAL_DIV_REFL = Miz3_inline.prove
 (`!x. ~(x = &0) ==> (x / x = &1)`,
  ("@binding:real.ml:760:4:REAL_DIV_REFL:0", {miz|!(x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_div:real->real->real) (x:real) (x:real) =
        (real_of_num:num->real)1 [1]
proof
  let x be real;
qed by REWRITE_TAC [real_div; REAL_MUL_RINV];
|miz}));;

let REAL_DIV_RMUL = Miz3_inline.prove
 (`!x y. ~(y = &0) ==> ((x / y) * y = x)`,
  ("@binding:real.ml:764:4:REAL_DIV_RMUL:0", {miz|!(x:real) (y:real).
    ~((y:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real)
        ((real_div:real->real->real) (x:real) (y:real))
        (y:real) =
        (x:real) [1] by SIMP_TAC [real_div; GSYM REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_RID];
|miz}));;

let REAL_DIV_LMUL = Miz3_inline.prove
 (`!x y. ~(y = &0) ==> (y * (x / y) = x)`,
  ("@binding:real.ml:768:4:REAL_DIV_LMUL:0", {miz|!(x:real) (y:real).
    ~((y:real) = (real_of_num:num->real)0)
    ==> (real_mul:real->real->real) (y:real)
        ((real_div:real->real->real) (x:real) (y:real)) =
        (x:real) [1]
proof
  !(x:real) (y:real).
      ~((y:real) = (real_of_num:num->real)0)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real) (x:real) (y:real))
          (y:real) =
          (x:real) [2] by REWRITE_TAC [REAL_DIV_RMUL];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_DIV_EQ_1 = Miz3_inline.prove
 (`!x y:real. x / y = &1 <=> x = y /\ ~(x = &0) /\ ~(y = &0)`,
  ("@binding:real.ml:772:4:REAL_DIV_EQ_1:0", {miz|!(x:real) (y:real).
    ((real_div:real->real->real) (x:real) (y:real) =
     (real_of_num:num->real)1) =
    ((x:real) = (y:real) /\
     ~((x:real) = (real_of_num:num->real)0) /\
     ~((y:real) = (real_of_num:num->real)0)) [1]
proof
  let x y be real;
  (x:real) = (real_of_num:num->real)0
  ==> ((real_mul:real->real->real) (x:real)
       ((real_inv:real->real) (y:real)) =
       (real_of_num:num->real)1) =
      ((x:real) = (y:real) /\
       ~((x:real) = (real_of_num:num->real)0) /\
       ~((y:real) = (real_of_num:num->real)0)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
    !(y:real).
        (y:real) = (real_of_num:num->real)0
        ==> ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [4]
    proof
      let y be real;
      assume (y:real) = (real_of_num:num->real)0 [5];
      ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_OF_NUM_EQ; ARITH]),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_RZERO]),3,5,6;
    !(y:real).
        ~((y:real) = (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [7]
    proof
      let y be real;
      assume ~((y:real) = (real_of_num:num->real)0) [8];
      ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_OF_NUM_EQ; ARITH]),3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_RZERO]),3,8,9;
    ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y = &0")),3,4,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO]),3,10;
  ~((x:real) = (real_of_num:num->real)0)
  ==> ((real_mul:real->real->real) (x:real)
       ((real_inv:real->real) (y:real)) =
       (real_of_num:num->real)1) =
      ((x:real) = (y:real) /\
       ~((x:real) = (real_of_num:num->real)0) /\
       ~((y:real) = (real_of_num:num->real)0)) [11]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [12];
    (y:real) = (real_of_num:num->real)0
    ==> ((real_mul:real->real->real) (x:real)
         ((real_inv:real->real) (y:real)) =
         (real_of_num:num->real)1) =
        ((x:real) = (y:real) /\ ~((y:real) = (real_of_num:num->real)0)) [13]
    proof
      assume (y:real) = (real_of_num:num->real)0 [14];
      ~((real_of_num:num->real)0 = (real_of_num:num->real)1) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_OF_NUM_EQ; ARITH]),12,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_RZERO]),12,14,15;
    ~((y:real) = (real_of_num:num->real)0)
    ==> ((real_mul:real->real->real) (x:real)
         ((real_inv:real->real) (y:real)) =
         (real_of_num:num->real)1) =
        ((x:real) = (y:real) /\ ~((y:real) = (real_of_num:num->real)0)) [16]
    proof
      assume ~((y:real) = (real_of_num:num->real)0) [17];
      (real_mul:real->real->real) (y:real)
      ((real_div:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) (y:real) ((real_of_num:num->real)1)
      ==> (x:real) = (y:real) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_DIV_LMUL; REAL_MUL_RID]),12,17;
      (real_div:real->real->real) (x:real) (y:real) =
      (real_of_num:num->real)1
      ==> (x:real) = (y:real) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "( * ) (y:real)")))),12,17,18;
      (real_mul:real->real->real) (x:real)
      ((real_inv:real->real) (y:real)) =
      (real_of_num:num->real)1
      ==> (x:real) = (y:real) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_DIV_REFL]),12,17,19;
      (x:real) = (y:real)
      ==> (real_mul:real->real->real) (x:real)
          ((real_inv:real->real) (y:real)) =
          (real_of_num:num->real)1 [21]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [GSYM real_div; REAL_DIV_REFL]),12,17;
      ((real_mul:real->real->real) (x:real)
       ((real_inv:real->real) (y:real)) =
       (real_of_num:num->real)1) =
      (x:real) =
      (y:real) [22] by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),12,17,20,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_RZERO]),12,17,22;
    ((real_mul:real->real->real) (x:real)
     ((real_inv:real->real) (y:real)) =
     (real_of_num:num->real)1) =
    ((x:real) = (y:real) /\ ~((y:real) = (real_of_num:num->real)0)) [23]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y = &0")),12,13,16;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO]),12,23;
  ((real_mul:real->real->real) (x:real)
   ((real_inv:real->real) (y:real)) =
   (real_of_num:num->real)1) =
  ((x:real) = (y:real) /\
   ~((x:real) = (real_of_num:num->real)0) /\
   ~((y:real) = (real_of_num:num->real)0)) [24]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div]),24;
|miz}));;

let REAL_ABS_INV = Miz3_inline.prove
 (`!x. abs(inv x) = inv(abs x)`,
  ("@binding:real.ml:782:4:REAL_ABS_INV:0", {miz|!(x:real).
    (real_abs:real->real) ((real_inv:real->real) (x:real)) =
    (real_inv:real->real) ((real_abs:real->real) (x:real)) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real) ((real_abs:real->real) (x:real)) =
      (real_abs:real->real) ((real_inv:real->real) (x:real)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_INV_0; REAL_ABS_0]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real) ((real_abs:real->real) (x:real)) =
      (real_abs:real->real) ((real_inv:real->real) (x:real)) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_abs:real->real) ((real_of_num:num->real)1) =
    (real_of_num:num->real)1 [6] by REWRITE_TAC [REAL_ABS_1];
    (real_abs:real->real)
    ((real_mul:real->real->real) (x:real)
    ((real_inv:real->real) (x:real))) =
    (real_of_num:num->real)1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) SUBST1_TAC (MATCH_MP REAL_MUL_RINV))),5,6;
    (real_mul:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) ((real_inv:real->real) (x:real))) =
    (real_of_num:num->real)1 [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_ABS_MUL]),5,7;
    (real_inv:real->real) ((real_abs:real->real) (x:real)) =
    (real_abs:real->real) ((real_inv:real->real) (x:real)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_RINV_UNIQ),5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_ABS_0]),5,9;
  (real_inv:real->real) ((real_abs:real->real) (x:real)) =
  (real_abs:real->real) ((real_inv:real->real) (x:real)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),10;
|miz}));;

let REAL_ABS_DIV = Miz3_inline.prove
 (`!x y. abs(x / y) = abs(x) / abs(y)`,
  ("@binding:real.ml:791:4:REAL_ABS_DIV:0", {miz|!(x:real) (y:real).
    (real_abs:real->real)
    ((real_div:real->real->real) (x:real) (y:real)) =
    (real_div:real->real->real) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [1] by REWRITE_TAC [real_div; REAL_ABS_INV; REAL_ABS_MUL];
|miz}));;

let REAL_INV_MUL = Miz3_inline.prove
 (`!x y. inv(x * y) = inv(x) * inv(y)`,
  ("@binding:real.ml:795:4:REAL_INV_MUL:0", {miz|!(x:real) (y:real).
    (real_inv:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_inv:real->real) (y:real)) [1]
proof
  let x y be real;
  (y:real) = (real_of_num:num->real)0
  ==> (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (y:real)) [2]
  proof
    assume (y:real) = (real_of_num:num->real)0 [3];
    assume (x:real) = (real_of_num:num->real)0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),4,3;
  ~((y:real) = (real_of_num:num->real)0)
  ==> (x:real) = (real_of_num:num->real)0
  ==> (real_inv:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (y:real)) [5]
  proof
    assume ~((y:real) = (real_of_num:num->real)0) [6];
    assume (x:real) = (real_of_num:num->real)0 [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),7,6;
  (y:real) = (real_of_num:num->real)0
  ==> ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (y:real)) [8]
  proof
    assume (y:real) = (real_of_num:num->real)0 [9];
    assume ~((x:real) = (real_of_num:num->real)0) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),10,9;
  ~((y:real) = (real_of_num:num->real)0)
  ==> ~((x:real) = (real_of_num:num->real)0)
  ==> (real_inv:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      (real_mul:real->real->real) ((real_inv:real->real) (x:real))
      ((real_inv:real->real) (y:real)) [11]
  proof
    assume ~((y:real) = (real_of_num:num->real)0) [12];
    assume ~((x:real) = (real_of_num:num->real)0) [13];
    (real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1) =
    (real_of_num:num->real)1 [14]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_MUL_LID]),13,12;
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real))
    ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
    (y:real)) =
    (real_of_num:num->real)1 [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM ((o) SUBST1_TAC (MATCH_MP REAL_MUL_LINV))),13,12,14;
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_inv:real->real) (y:real)))
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_of_num:num->real)1 [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC
     (parse_term
        "(real_mul:real->real->real) ((real_mul:real->real->real) (a:real) (b:real))\n((real_mul:real->real->real) (c:real) (d:real)) =\n(real_mul:real->real->real) ((real_mul:real->real->real) (a:real) (c:real))\n((real_mul:real->real->real) (b:real) (d:real))")]),13,12,15;
    (real_inv:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_inv:real->real) (y:real)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV_UNIQ),13,12,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_INV_0; REAL_MUL_LZERO; REAL_MUL_RZERO]),13,12,17;
qed
  by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "x = &0"; parse_term "y = &0"]),2,5,8,11;
|miz}));;

let REAL_INV_DIV = Miz3_inline.prove
 (`!x y. inv(x / y) = y / x`,
  ("@binding:real.ml:805:4:REAL_INV_DIV:0", {miz|!(x:real) (y:real).
    (real_inv:real->real)
    ((real_div:real->real->real) (x:real) (y:real)) =
    (real_div:real->real->real) (y:real) (x:real) [1]
proof
  !(x:real) (y:real).
      (real_mul:real->real->real) ((real_inv:real->real) (x:real))
      (y:real) =
      (real_mul:real->real->real) (y:real)
      ((real_inv:real->real) (x:real)) [2]
    by MATCH_ACCEPT_TAC REAL_MUL_SYM;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_INV_INV; REAL_INV_MUL]),2;
|miz}));;

let REAL_POW_MUL = Miz3_inline.prove
 (`!x y n. (x * y) pow n = (x pow n) * (y pow n)`,
  ("@binding:real.ml:810:4:REAL_POW_MUL:0", {miz|!(x:real) (y:real) (n:num).
    (real_pow:real->num->real)
    ((real_mul:real->real->real) (x:real) (y:real))
    (n:num) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real) (x:real) (n:num))
    ((real_pow:real->num->real) (y:real) (n:num)) [1]
proof
  let x be real;
  let y be real;
  (real_pow:real->num->real)
  ((real_mul:real->real->real) (x:real) (y:real))
  0 =
  (real_mul:real->real->real) ((real_pow:real->num->real) (x:real) 0)
  ((real_pow:real->num->real) (y:real) 0) [2]
    by ASM_REWRITE_TAC [real_pow; REAL_MUL_LID; REAL_MUL_AC];
  !(n:num).
      (real_pow:real->num->real)
      ((real_mul:real->real->real) (x:real) (y:real))
      (n:num) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (y:real) (n:num))
      ==> (real_pow:real->num->real)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((SUC:num->num) (n:num)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num)))
          ((real_pow:real->num->real) (y:real)
          ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real)
           ((real_mul:real->real->real) (x:real) (y:real))
           (n:num) =
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (n:num))
           ((real_pow:real->num->real) (y:real) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_LID; REAL_MUL_AC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_INV = Miz3_inline.prove
 (`!x n. (inv x) pow n = inv(x pow n)`,
  ("@binding:real.ml:815:4:REAL_POW_INV:0", {miz|!(x:real) (n:num).
    (real_pow:real->num->real) ((real_inv:real->real) (x:real)) (n:num) =
    (real_inv:real->real) ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let x be real;
  (real_pow:real->num->real) ((real_inv:real->real) (x:real)) 0 =
  (real_inv:real->real) ((real_pow:real->num->real) (x:real) 0) [2]
    by ASM_REWRITE_TAC [real_pow; REAL_INV_1; REAL_INV_MUL];
  !(n:num).
      (real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (n:num) =
      (real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (n:num))
      ==> (real_pow:real->num->real) ((real_inv:real->real) (x:real))
          ((SUC:num->num) (n:num)) =
          (real_inv:real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real) ((real_inv:real->real) (x:real))
           (n:num) =
           (real_inv:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_INV_1; REAL_INV_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_INV_POW = Miz3_inline.prove
 (`!x n. inv(x pow n) = (inv x) pow n`,
  ("@binding:real.ml:820:4:REAL_INV_POW:0", {miz|!(x:real) (n:num).
    (real_inv:real->real) ((real_pow:real->num->real) (x:real) (n:num)) =
    (real_pow:real->num->real) ((real_inv:real->real) (x:real)) (n:num) [1] by REWRITE_TAC [REAL_POW_INV];
|miz}));;

let REAL_POW_DIV = Miz3_inline.prove
 (`!x y n. (x / y) pow n = (x pow n) / (y pow n)`,
  ("@binding:real.ml:824:4:REAL_POW_DIV:0", {miz|!(x:real) (y:real) (n:num).
    (real_pow:real->num->real)
    ((real_div:real->real->real) (x:real) (y:real))
    (n:num) =
    (real_div:real->real->real)
    ((real_pow:real->num->real) (x:real) (n:num))
    ((real_pow:real->num->real) (y:real) (n:num)) [1] by REWRITE_TAC [real_div; REAL_POW_MUL; REAL_POW_INV];
|miz}));;

let REAL_DIV_EQ_0 = Miz3_inline.prove
 (`!x y. x / y = &0 <=> x = &0 \/ y = &0`,
  ("@binding:real.ml:828:4:REAL_DIV_EQ_0:0", {miz|!(x:real) (y:real).
    ((real_div:real->real->real) (x:real) (y:real) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 \/
     (y:real) = (real_of_num:num->real)0) [1] by REWRITE_TAC [real_div; REAL_INV_EQ_0; REAL_ENTIRE];
|miz}));;

let REAL_POW_ADD = Miz3_inline.prove
 (`!x m n. x pow (m + n) = x pow m * x pow n`,
  ("@binding:real.ml:832:4:REAL_POW_ADD:0", {miz|!(x:real) (m:num) (n:num).
    (real_pow:real->num->real) (x:real) ((m:num) + (n:num)) =
    (real_mul:real->real->real)
    ((real_pow:real->num->real) (x:real) (m:num))
    ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let x be real;
  !(n:num).
      (real_pow:real->num->real) (x:real) (0 + (n:num)) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
      ((real_pow:real->num->real) (x:real) (n:num)) [2]
    by ASM_REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_MUL_LID; REAL_MUL_ASSOC];
  !(m:num).
      (!(n:num).
           (real_pow:real->num->real) (x:real) ((m:num) + (n:num)) =
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (m:num))
           ((real_pow:real->num->real) (x:real) (n:num)))
      ==> (!(n:num).
               (real_pow:real->num->real) (x:real)
               ((SUC:num->num) (m:num) + (n:num)) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (m:num)))
               ((real_pow:real->num->real) (x:real) (n:num))) [3]
  proof
    let m be num;
    assume !(n:num).
               (real_pow:real->num->real) (x:real) ((m:num) + (n:num)) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (m:num))
               ((real_pow:real->num->real) (x:real) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_MUL_LID; REAL_MUL_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_NZ = Miz3_inline.prove
 (`!x n. ~(x = &0) ==> ~(x pow n = &0)`,
  ("@binding:real.ml:837:4:REAL_POW_NZ:0", {miz|!(x:real) (n:num).
    ~((x:real) = (real_of_num:num->real)0)
    ==> ~((real_pow:real->num->real) (x:real) (n:num) =
          (real_of_num:num->real)0) [1]
proof
  let x be real;
  ~((x:real) = (real_of_num:num->real)0)
  ==> ~((real_pow:real->num->real) (x:real) 0 =
        (real_of_num:num->real)0) [2]
    by REWRITE_TAC [real_pow; REAL_OF_NUM_EQ; ARITH];
  !(n:num).
      (~((x:real) = (real_of_num:num->real)0)
       ==> ~((real_pow:real->num->real) (x:real) (n:num) =
             (real_of_num:num->real)0))
      ==> ~((x:real) = (real_of_num:num->real)0)
      ==> ~((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (n:num)) =
            (real_of_num:num->real)0) [3]
  proof
    let n be num;
    assume ~((x:real) = (real_of_num:num->real)0)
           ==> ~((real_pow:real->num->real) (x:real) (n:num) =
                 (real_of_num:num->real)0) [4];
    ~((x:real) = (real_of_num:num->real)0)
    ==> ~((real_mul:real->real->real) (x:real)
          ((real_pow:real->num->real) (x:real) (n:num)) =
          (real_of_num:num->real)0) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [REAL_ENTIRE]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow; REAL_OF_NUM_EQ; ARITH]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_SUB = Miz3_inline.prove
 (`!x m n. ~(x = &0) /\ m <= n ==> (x pow (n - m) = x pow n / x pow m)`,
  ("@binding:real.ml:843:4:REAL_POW_SUB:0", {miz|!(x:real) (m:num) (n:num).
    ~((x:real) = (real_of_num:num->real)0) /\ (m:num) <= (n:num)
    ==> (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) =
        (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (x:real) (m:num)) [1]
proof
  !(n:num) (m:num) (x:real).
      ~((x:real) = (real_of_num:num->real)0) /\ (m:num) <= (n:num)
      ==> (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) =
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (x:real) (m:num)) [2]
  proof
    let n m be num;
    let x be real;
    ~((x:real) = (real_of_num:num->real)0)
    ==> (m:num) <= (n:num)
    ==> (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) =
        (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (x:real) (m:num)) [3]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [4];
      !(d:num).
          (real_pow:real->num->real) (x:real)
          (((m:num) + (d:num)) - (m:num)) =
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) ((m:num) + (d:num)))
          ((real_pow:real->num->real) (x:real) (m:num)) [5]
      proof
        let d be num;
        ~((real_pow:real->num->real) (x:real) (m:num) =
          (real_of_num:num->real)0) [6]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_POW_NZ),4,4;
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_pow:real->num->real) (x:real) (m:num)) =
        (real_of_num:num->real)1 [7]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_MUL_LINV),4,6;
        (real_of_num:num->real)1 =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_pow:real->num->real) (x:real) (m:num)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),4,7;
        (real_mul:real->real->real) ((real_of_num:num->real)1) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_pow:real->num->real) (x:real) (m:num))) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,8;
        (real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (d:num)) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_pow:real->num->real) (x:real) (d:num)) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),4,9;
        (real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (d:num)) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (d:num))) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),4,10;
        (real_pow:real->num->real) (x:real) (d:num) =
        (real_mul:real->real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (m:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (d:num))) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID]),4,11;
        (real_pow:real->num->real) (x:real) (d:num) =
        (real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (d:num)))
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (m:num))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),4,12;
        (real_pow:real->num->real) (x:real) (d:num) =
        (real_div:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (d:num)))
        ((real_pow:real->num->real) (x:real) (m:num)) [14]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div]),4,13;
        (real_pow:real->num->real) (x:real) (d:num) =
        (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) ((m:num) + (d:num)))
        ((real_pow:real->num->real) (x:real) (m:num)) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD]),4,14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_SUB2]),4,15;
      (?(d:num). (n:num) = (m:num) + (d:num))
      ==> (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) =
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (x:real) (m:num)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN SUBST1_TAC)),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_EXISTS]),4,16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_LT_LCANCEL_IMP = Miz3_inline.prove
 (`!x y z. &0 < x /\ x * y < x * z ==> y < z`,
  ("@binding:real.ml:856:4:REAL_LT_LCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [1]
proof
  let x y z be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_mul:real->real->real) (x:real) (z:real))
  ==> (real_lt:real->real->bool) (y:real) (z:real) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
        ((real_mul:real->real->real) (x:real) (y:real)))
        ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
        ((real_mul:real->real->real) (x:real) (z:real)))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [4]
    proof
      assume (real_mul:real->real->real)
             ((real_inv:real->real) (x:real))
             (x:real) =
             (real_of_num:num->real)1 [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_LID]),5;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_mul:real->real->real) (x:real) (y:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_mul:real->real->real) (x:real) (z:real)))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) ((o) ASSUME_TAC (MATCH_MP REAL_MUL_LINV)) (MATCH_MP REAL_LT_IMP_NZ))),3,4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real))
    ==> (real_lt:real->real->bool) (y:real) (z:real) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_LMUL))),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) ((o) MP_TAC (uncurry CONJ)) (f_f_ (MATCH_MP REAL_LT_INV) I))
     CONJ_PAIR)),3,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC (CONJUNCT1 th)) (MP_TAC th))),2;
|miz}));;

let REAL_LT_RCANCEL_IMP = Miz3_inline.prove
 (`!x y z. &0 < z /\ x * z < y * z ==> x < y`,
  ("@binding:real.ml:865:4:REAL_LT_RCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real))
    ==> (real_lt:real->real->bool) (x:real) (y:real) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (z:real) (x:real))
      ((real_mul:real->real->real) (z:real) (y:real))
      ==> (real_lt:real->real->bool) (x:real) (y:real) [2]
    by REWRITE_TAC [REAL_LT_LCANCEL_IMP];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_LE_LCANCEL_IMP = Miz3_inline.prove
 (`!x y z. &0 < x /\ x * y <= x * z ==> y <= z`,
  ("@binding:real.ml:869:4:REAL_LE_LCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real))
    ==> (real_le:real->real->bool) (y:real) (z:real) [1]
proof
  let x y z be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      ((real_lt:real->real->bool)
       ((real_mul:real->real->real) (x:real) (y:real))
       ((real_mul:real->real->real) (x:real) (z:real)) \/
       (x:real) = (real_of_num:num->real)0 \/
       (y:real) = (z:real))
  ==> (real_lt:real->real->bool) (y:real) (z:real) \/
      (y:real) = (z:real) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LT_REFL]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      ((real_lt:real->real->bool)
       ((real_mul:real->real->real) (x:real) (y:real))
       ((real_mul:real->real->real) (x:real) (z:real)) \/
       (x:real) = (real_of_num:num->real)0 \/
       (y:real) = (z:real))
  ==> (real_lt:real->real->bool) (y:real) (z:real) \/
      (y:real) = (z:real) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_mul:real->real->real) (x:real) (z:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) (y:real) (z:real) \/
        (y:real) = (z:real) [6]
    proof
      assume (real_lt:real->real->bool)
             ((real_mul:real->real->real) (x:real) (y:real))
             ((real_mul:real->real->real) (x:real) (z:real)) [7];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [8];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_mul:real->real->real) (x:real) (z:real)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,8,7;
      ?(x:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_mul:real->real->real) (x:real) (z:real)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "x:real")),5,8,7,9;
      (real_lt:real->real->bool) (y:real) (z:real) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),5,8,7,10;
      (real_lt:real->real->bool) (y:real) (z:real) \/
      (y:real) = (z:real) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),5,8,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,7,12;
    (y:real) = (z:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) (y:real) (z:real) \/
        (y:real) = (z:real) [13]
    proof
      assume (y:real) = (z:real) [14];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,15,14;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    ((real_lt:real->real->bool)
     ((real_mul:real->real->real) (x:real) (y:real))
     ((real_mul:real->real->real) (x:real) (z:real)) \/
     (y:real) = (z:real))
    ==> (real_lt:real->real->bool) (y:real) (z:real) \/
        (y:real) = (z:real) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),5,6,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_LT_REFL]),5,16;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
  ((real_lt:real->real->bool)
   ((real_mul:real->real->real) (x:real) (y:real))
   ((real_mul:real->real->real) (x:real) (z:real)) \/
   (x:real) = (real_of_num:num->real)0 \/
   (y:real) = (z:real))
  ==> (real_lt:real->real->bool) (y:real) (z:real) \/
      (y:real) = (z:real) [17]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LT; REAL_EQ_MUL_LCANCEL]),17;
|miz}));;

let REAL_LE_RCANCEL_IMP = Miz3_inline.prove
 (`!x y z. &0 < z /\ x * z <= y * z ==> x <= y`,
  ("@binding:real.ml:877:4:REAL_LE_RCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real))
    ==> (real_le:real->real->bool) (x:real) (y:real) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real) (z:real) (x:real))
      ((real_mul:real->real->real) (z:real) (y:real))
      ==> (real_le:real->real->bool) (x:real) (y:real) [2]
    by REWRITE_TAC [REAL_LE_LCANCEL_IMP];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_LE_RMUL_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x * z <= y * z <=> x <= y)`,
  ("@binding:real.ml:881:4:REAL_LE_RMUL_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) =
        (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_LE_RMUL; REAL_LE_RCANCEL_IMP; REAL_LT_IMP_LE];
|miz}));;

let REAL_LE_LMUL_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (z * x <= z * y <=> x <= y)`,
  ("@binding:real.ml:885:4:REAL_LE_LMUL_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (z:real) (x:real))
        ((real_mul:real->real->real) (z:real) (y:real)) =
        (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_LE_RMUL_EQ; REAL_MUL_SYM];
|miz}));;

let REAL_LT_RMUL_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x * z < y * z <=> x < y)`,
  ("@binding:real.ml:889:4:REAL_LT_RMUL_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        ((real_mul:real->real->real) (y:real) (z:real)) =
        (real_lt:real->real->bool) (x:real) (y:real) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_LE_RMUL_EQ];
|miz}));;

let REAL_LT_LMUL_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (z * x < z * y <=> x < y)`,
  ("@binding:real.ml:893:4:REAL_LT_LMUL_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (z:real) (x:real))
        ((real_mul:real->real->real) (z:real) (y:real)) =
        (real_lt:real->real->bool) (x:real) (y:real) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_LE_LMUL_EQ];
|miz}));;

let REAL_LE_MUL_EQ = Miz3_inline.prove
 (`(!x y. &0 < x ==> (&0 <= x * y <=> &0 <= y)) /\
   (!x y. &0 < y ==> (&0 <= x * y <=> &0 <= x))`,
  ("@binding:real.ml:897:4:REAL_LE_MUL_EQ:0", {miz|(!(x:real) (y:real).
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) (x:real) (y:real)) =
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)) /\
(!(x:real) (y:real).
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) (x:real) (y:real)) =
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)) [1] by MESON_TAC [REAL_LE_LMUL_EQ; REAL_LE_RMUL_EQ; REAL_MUL_LZERO; REAL_MUL_RZERO];
|miz}));;

let REAL_LT_MUL_EQ = Miz3_inline.prove
 (`(!x y. &0 < x ==> (&0 < x * y <=> &0 < y)) /\
   (!x y. &0 < y ==> (&0 < x * y <=> &0 < x))`,
  ("@binding:real.ml:902:4:REAL_LT_MUL_EQ:0", {miz|(!(x:real) (y:real).
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) (x:real) (y:real)) =
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)) /\
(!(x:real) (y:real).
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_mul:real->real->real) (x:real) (y:real)) =
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)) [1] by MESON_TAC [REAL_LT_LMUL_EQ; REAL_LT_RMUL_EQ; REAL_MUL_LZERO; REAL_MUL_RZERO];
|miz}));;

let REAL_MUL_POS_LT = Miz3_inline.prove
 (`!x y. &0 < x * y <=> &0 < x /\ &0 < y \/ x < &0 /\ y < &0`,
  ("@binding:real.ml:907:4:REAL_MUL_POS_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  let x y be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [4]
    proof
      assume (y:real) = (real_of_num:num->real)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [6]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,7;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [8]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 3 (STRIP_ASSUME_TAC (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),3,4,6,8;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [10]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [11];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [12]
    proof
      assume (y:real) = (real_of_num:num->real)0 [13];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,13;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [14]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [15];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (y:real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) [16]
        by REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (y:real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,15,16;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST ((o) ((o) MP_TAC (MATCH_MP REAL_LT_MUL)) (end_itlist CONJ))),11,15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,15,18;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [19]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [20];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
          (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [21] by REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
      (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,20,21;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST ((o) ((o) MP_TAC (MATCH_MP REAL_LT_MUL)) (end_itlist CONJ))),11,20,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,20,23;
  qed
    by MIZ3_HOL_BRANCHES [""] 3 (STRIP_ASSUME_TAC (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),11,12,14,19;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (x:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [24]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real) (x:real)) [25];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [26]
    proof
      assume (y:real) = (real_of_num:num->real)0 [27];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),25,27;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [28]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [29];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (y:real)
          ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [30] by REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (y:real)
      ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),25,29,30;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST ((o) ((o) MP_TAC (MATCH_MP REAL_LT_MUL)) (end_itlist CONJ))),25,29,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),25,29,32;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) (x:real) (y:real)) =
        ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [33]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [34];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
          ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [35] by REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
      ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (x:real) (y:real)) =
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [36]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),25,34,35;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [37]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUM_LIST ((o) ((o) MP_TAC (MATCH_MP REAL_LT_MUL)) (end_itlist CONJ))),25,34,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),25,34,37;
  qed
    by MIZ3_HOL_BRANCHES [""] 3 (STRIP_ASSUME_TAC (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),25,26,28,33;
qed
  by MIZ3_HOL_BRANCHES [] 3 (STRIP_ASSUME_TAC (SPEC (parse_term "x:real") REAL_LT_NEGTOTAL)),2,10,24;
|miz}));;

let REAL_MUL_POS_LE = Miz3_inline.prove
 (`!x y. &0 <= x * y <=>
         x = &0 \/ y = &0 \/ &0 < x /\ &0 < y \/ x < &0 /\ y < &0`,
  ("@binding:real.ml:916:4:REAL_MUL_POS_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((x:real) = (real_of_num:num->real)0 \/
     (y:real) = (real_of_num:num->real)0 \/
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real).
      (((x:real) = (real_of_num:num->real)0 \/
        (y:real) = (real_of_num:num->real)0) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) =
      ((x:real) = (real_of_num:num->real)0 \/
       (y:real) = (real_of_num:num->real)0 \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [2]
    by REAL_ARITH_TAC;
  !(x:real) (y:real).
      ((real_mul:real->real->real) (x:real) (y:real) =
       (real_of_num:num->real)0 \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (x:real) (y:real))) =
      ((x:real) = (real_of_num:num->real)0 \/
       (y:real) = (real_of_num:num->real)0 \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_POS_LT; REAL_ENTIRE]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 <= x <=> x = &0 \\/ &0 < x")]),3;
|miz}));;

let REAL_LE_RDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x <= y / z <=> x * z <= y)`,
  ("@binding:real.ml:922:4:REAL_LE_RDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool) (x:real)
        ((real_div:real->real->real) (y:real) (z:real)) =
        (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        (y:real) [1]
proof
  !(x:real) (z:real) (y:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
      ==> (real_le:real->real->bool) (x:real)
          ((real_div:real->real->real) (y:real) (z:real)) =
          (real_le:real->real->bool)
          ((real_mul:real->real->real) (x:real) (z:real))
          (y:real) [2]
  proof
    let x z y be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (z:real) [3];
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) (y:real) (z:real))
    (z:real)) =
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (z:real))
    (y:real) [4] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [real_div;
  GSYM REAL_MUL_ASSOC;
  REAL_MUL_LINV;
  REAL_MUL_RID;
  REAL_LT_IMP_NZ]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP REAL_LE_RMUL_EQ th)])),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_LDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x / z <= y <=> x <= y * z)`,
  ("@binding:real.ml:930:4:REAL_LE_LDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_div:real->real->real) (x:real) (z:real))
        (y:real) =
        (real_le:real->real->bool) (x:real)
        ((real_mul:real->real->real) (y:real) (z:real)) [1]
proof
  let x y z be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) [2];
  (real_le:real->real->bool)
  ((real_mul:real->real->real)
   ((real_div:real->real->real) (x:real) (z:real))
  (z:real))
  ((real_mul:real->real->real) (y:real) (z:real)) =
  (real_le:real->real->bool) (x:real)
  ((real_mul:real->real->real) (y:real) (z:real)) [3] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [real_div;
  GSYM REAL_MUL_ASSOC;
  REAL_MUL_LINV;
  REAL_MUL_RID;
  REAL_LT_IMP_NZ]),2;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP REAL_LE_RMUL_EQ th)])),2,3;
|miz}));;

let REAL_LT_RDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x < y / z <=> x * z < y)`,
  ("@binding:real.ml:938:4:REAL_LT_RDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool) (x:real)
        ((real_div:real->real->real) (y:real) (z:real)) =
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (z:real))
        (y:real) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_LE_LDIV_EQ];
|miz}));;

let REAL_LT_LDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x / z < y <=> x < y * z)`,
  ("@binding:real.ml:942:4:REAL_LT_LDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_div:real->real->real) (x:real) (z:real))
        (y:real) =
        (real_lt:real->real->bool) (x:real)
        ((real_mul:real->real->real) (y:real) (z:real)) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_LE_RDIV_EQ];
|miz}));;

let REAL_EQ_RDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> ((x = y / z) <=> (x * z = y))`,
  ("@binding:real.ml:946:4:REAL_EQ_RDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> ((x:real) = (real_div:real->real->real) (y:real) (z:real)) =
        (real_mul:real->real->real) (x:real) (z:real) =
        (y:real) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
      ==> ((real_le:real->real->bool) (x:real)
           ((real_div:real->real->real) (y:real) (z:real)) /\
           (real_le:real->real->bool)
           ((real_div:real->real->real) (y:real) (z:real))
           (x:real)) =
          ((real_le:real->real->bool)
           ((real_mul:real->real->real) (x:real) (z:real))
           (y:real) /\
           (real_le:real->real->bool) (y:real)
           ((real_mul:real->real->real) (x:real) (z:real))) [2]
    by SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM]),2;
|miz}));;

let REAL_EQ_LDIV_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> ((x / z = y) <=> (x = y * z))`,
  ("@binding:real.ml:951:4:REAL_EQ_LDIV_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> ((real_div:real->real->real) (x:real) (z:real) = (y:real)) =
        (x:real) =
        (real_mul:real->real->real) (y:real) (z:real) [1]
proof
  !(x:real) (y:real) (z:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
      ==> ((real_le:real->real->bool)
           ((real_div:real->real->real) (x:real) (z:real))
           (y:real) /\
           (real_le:real->real->bool) (y:real)
           ((real_div:real->real->real) (x:real) (z:real))) =
          ((real_le:real->real->bool) (x:real)
           ((real_mul:real->real->real) (y:real) (z:real)) /\
           (real_le:real->real->bool)
           ((real_mul:real->real->real) (y:real) (z:real))
           (x:real)) [2] by SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM]),2;
|miz}));;

let REAL_LT_DIV2_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x / z < y / z <=> x < y)`,
  ("@binding:real.ml:956:4:REAL_LT_DIV2_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_div:real->real->real) (x:real) (z:real))
        ((real_div:real->real->real) (y:real) (z:real)) =
        (real_lt:real->real->bool) (x:real) (y:real) [1] by SIMP_TAC [real_div; REAL_LT_RMUL_EQ; REAL_LT_INV_EQ];
|miz}));;

let REAL_LE_DIV2_EQ = Miz3_inline.prove
 (`!x y z. &0 < z ==> (x / z <= y / z <=> x <= y)`,
  ("@binding:real.ml:960:4:REAL_LE_DIV2_EQ:0", {miz|!(x:real) (y:real) (z:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real)
    ==> (real_le:real->real->bool)
        ((real_div:real->real->real) (x:real) (z:real))
        ((real_div:real->real->real) (y:real) (z:real)) =
        (real_le:real->real->bool) (x:real) (y:real) [1] by SIMP_TAC [real_div; REAL_LE_RMUL_EQ; REAL_LT_INV_EQ];
|miz}));;

let REAL_MUL_2 = Miz3_inline.prove
 (`!x. &2 * x = x + x`,
  ("@binding:real.ml:964:4:REAL_MUL_2:0", {miz|!(x:real).
    (real_mul:real->real->real) ((real_of_num:num->real)2) (x:real) =
    (real_add:real->real->real) (x:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let REAL_POW_EQ_0 = Miz3_inline.prove
 (`!x n. (x pow n = &0) <=> (x = &0) /\ ~(n = 0)`,
  ("@binding:real.ml:968:4:REAL_POW_EQ_0:0", {miz|!(x:real) (n:num).
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 /\ ~((n:num) = 0)) [1]
proof
  let x be real;
  ~((real_of_num:num->real)1 = (real_of_num:num->real)0) [2]
    by REAL_ARITH_TAC;
  ((real_pow:real->num->real) (x:real) 0 = (real_of_num:num->real)0) =
  ((x:real) = (real_of_num:num->real)0 /\ ~(0 = 0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [NOT_SUC; real_pow; REAL_ENTIRE]),2;
  !(n:num).
      ((real_pow:real->num->real) (x:real) (n:num) =
       (real_of_num:num->real)0) =
      ((x:real) = (real_of_num:num->real)0 /\ ~((n:num) = 0))
      ==> ((real_pow:real->num->real) (x:real) ((SUC:num->num) (n:num)) =
           (real_of_num:num->real)0) =
          ((x:real) = (real_of_num:num->real)0 /\
           ~((SUC:num->num) (n:num) = 0)) [4]
  proof
    let n be num;
    assume ((real_pow:real->num->real) (x:real) (n:num) =
            (real_of_num:num->real)0) =
           ((x:real) = (real_of_num:num->real)0 /\ ~((n:num) = 0)) [5];
    ((x:real) = (real_of_num:num->real)0 \/
     (x:real) = (real_of_num:num->real)0 /\ ~((n:num) = 0)) =
    (x:real) =
    (real_of_num:num->real)0 [6]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC TAUT),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NOT_SUC; real_pow; REAL_ENTIRE]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let REAL_LE_MUL2 = Miz3_inline.prove
 (`!w x y z. &0 <= w /\ w <= x /\ &0 <= y /\ y <= z
             ==> w * y <= x * z`,
  ("@binding:real.ml:975:4:REAL_LE_MUL2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_le:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) (y:real) (z:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1]
proof
  !(w:real) (y:real) (x:real) (z:real).
      (real_le:real->real->bool) (y:real) (z:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_le:real->real->bool) (w:real) (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (w:real)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) (w:real) (y:real))
          ((real_mul:real->real->real) (x:real) (z:real)) [2]
  proof
    let w y x z be real;
    assume (real_le:real->real->bool) (y:real) (z:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    assume (real_le:real->real->bool) (w:real) (x:real) [5];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (w:real) [6];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_le:real->real->bool) (y:real) (z:real) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (y:real))
    ((real_mul:real->real->real) (w:real) (z:real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,3,7;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) (y:real) (z:real) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    ?(y:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
        (real_le:real->real->bool) (y:real) (z:real) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:real")),6,5,4,3,9;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (z:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,10;
    (real_le:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (z:real) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,11;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (z:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),6,5,4,3,12;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (y:real))
    ((real_mul:real->real->real) (w:real) (z:real)) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (z:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,13;
    ?(y':real).
        (real_le:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        (y':real) /\
        (real_le:real->real->bool) (y':real)
        ((real_mul:real->real->real) (x:real) (z:real)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(real_mul:real->real->real) (w:real) (z:real)")),6,5,4,3,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LT_MUL2 = Miz3_inline.prove
 (`!w x y z. &0 <= w /\ w < x /\ &0 <= y /\ y < z
             ==> w * y < x * z`,
  ("@binding:real.ml:985:4:REAL_LT_MUL2:0", {miz|!(w:real) (x:real) (y:real) (z:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_lt:real->real->bool) (w:real) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) (y:real) (z:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        ((real_mul:real->real->real) (x:real) (z:real)) [1]
proof
  !(w:real) (y:real) (x:real) (z:real).
      (real_lt:real->real->bool) (y:real) (z:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_lt:real->real->bool) (w:real) (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (w:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (w:real) (y:real))
          ((real_mul:real->real->real) (x:real) (z:real)) [2]
  proof
    let w y x z be real;
    assume (real_lt:real->real->bool) (y:real) (z:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    assume (real_lt:real->real->bool) (w:real) (x:real) [5];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (w:real) [6];
    (real_le:real->real->bool) (y:real) (z:real) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),6,5,4,3,3;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real) /\
    (real_le:real->real->bool) (y:real) (z:real) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,7;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (y:real))
    ((real_mul:real->real->real) (w:real) (z:real)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,3,8;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) (y:real) (z:real) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    ?(y:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
        (real_lt:real->real->bool) (y:real) (z:real) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:real")),6,5,4,3,10;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),6,5,4,3,11;
    (real_lt:real->real->bool) (w:real) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (w:real) (z:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RMUL),6,5,4,3,13;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (w:real) (y:real))
    ((real_mul:real->real->real) (w:real) (z:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (w:real) (z:real))
    ((real_mul:real->real->real) (x:real) (z:real)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,14;
    ?(y':real).
        (real_le:real->real->bool)
        ((real_mul:real->real->real) (w:real) (y:real))
        (y':real) /\
        (real_lt:real->real->bool) (y':real)
        ((real_mul:real->real->real) (x:real) (z:real)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(real_mul:real->real->real) (w:real) (z:real)")),6,5,4,3,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),6,5,4,3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LT_SQUARE = Miz3_inline.prove
 (`!x. (&0 < x * x) <=> ~(x = &0)`,
  ("@binding:real.ml:996:4:REAL_LT_SQUARE:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (x:real)) =
    ~((x:real) = (real_of_num:num->real)0) [1]
proof
  let x be real;
  ~((real_mul:real->real->real) (x:real) (x:real) =
    (real_of_num:num->real)0) =
  ~((x:real) = (real_of_num:num->real)0) [2]
    by REWRITE_TAC [REAL_ENTIRE];
  ~((real_of_num:num->real)0 =
    (real_mul:real->real->real) (x:real) (x:real)) =
  ~((x:real) = (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [EQ_SYM_EQ]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LT_LE; REAL_LE_SQUARE]),3;
|miz}));;

let REAL_POW_1 = Miz3_inline.prove
 (`!x. x pow 1 = x`,
  ("@binding:real.ml:1002:4:REAL_POW_1:0", {miz|!(x:real). (real_pow:real->num->real) (x:real) 1 = (x:real) [1]
proof
  !(x:real).
      (real_pow:real->num->real) (x:real) ((SUC:num->num) 0) = (x:real) [2]
    by REWRITE_TAC [real_pow; REAL_MUL_RID];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [num_CONV (parse_term "1")]),2;
|miz}));;

let REAL_POW_ONE = Miz3_inline.prove
 (`!n. &1 pow n = &1`,
  ("@binding:real.ml:1007:4:REAL_POW_ONE:0", {miz|!(n:num).
    (real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) =
    (real_of_num:num->real)1 [1]
proof
  (real_pow:real->num->real) ((real_of_num:num->real)1) 0 =
  (real_of_num:num->real)1 [2]
    by ASM_REWRITE_TAC [real_pow; REAL_MUL_LID];
  !(n:num).
      (real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) =
      (real_of_num:num->real)1
      ==> (real_pow:real->num->real) ((real_of_num:num->real)1)
          ((SUC:num->num) (n:num)) =
          (real_of_num:num->real)1 [3]
  proof
    let n be num;
    assume (real_pow:real->num->real) ((real_of_num:num->real)1)
           (n:num) =
           (real_of_num:num->real)1 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_LID]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_LT_INV2 = Miz3_inline.prove
 (`!x y. &0 < x /\ x < y ==> inv(y) < inv(x)`,
  ("@binding:real.ml:1011:4:REAL_LT_INV2:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) [1]
proof
  !(y:real) (x:real).
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
          ((real_inv:real->real) (x:real)) [2]
  proof
    let y x be real;
    assume (real_lt:real->real->bool) (x:real) (y:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [5]
      by REAL_ARITH_TAC;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),4,3,6;
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((x:real) = (real_of_num:num->real)0) [8] by REAL_ARITH_TAC;
    ~((x:real) = (real_of_num:num->real)0) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,8;
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV),4,3,9;
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ~((y:real) = (real_of_num:num->real)0) [11] by REAL_ARITH_TAC;
    ~((y:real) = (real_of_num:num->real)0) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,11;
    (real_mul:real->real->real) ((real_inv:real->real) (y:real))
    (y:real) =
    (real_of_num:num->real)1 [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV),4,3,12;
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 /\
    (real_mul:real->real->real) ((real_inv:real->real) (y:real))
    (y:real) =
    (real_of_num:num->real)1 [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,13;
    (real_mul:real->real->real) ((real_inv:real->real) (x:real))
    (x:real) =
    (real_of_num:num->real)1 /\
    (real_mul:real->real->real) ((real_inv:real->real) (y:real))
    (y:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
        ((real_mul:real->real->real) (x:real) (y:real)))
        ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
        ((real_mul:real->real->real) (x:real) (y:real))) [15]
    proof
      assume (real_mul:real->real->real)
             ((real_inv:real->real) (x:real))
             (x:real) =
             (real_of_num:num->real)1 /\
             (real_mul:real->real->real)
             ((real_inv:real->real) (y:real))
             (y:real) =
             (real_of_num:num->real)1 [16];
      (real_lt:real->real->bool)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (x:real)
       ((real_inv:real->real) (y:real)))
      (y:real))
      (y:real) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_MUL_RID]),4,3,16;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
       (x:real))
      (y:real))
      (y:real) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [REAL_MUL_SYM]),4,3,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_LID]),4,3,16,18;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
    ((real_mul:real->real->real) (x:real) (y:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_mul:real->real->real) (x:real) (y:real))) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(inv x * x = &1) /\\ (inv y * y = &1)") ASSUME_TAC),4,3,14,15;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
    ((real_mul:real->real->real) (x:real) (y:real)))
    ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
    ((real_mul:real->real->real) (x:real) (y:real))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,19;
    ?(z:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
        (z:real))
        ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
        (z:real)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(real_mul:real->real->real) (x:real) (y:real)")),4,3,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),4,3,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_INV2 = Miz3_inline.prove
 (`!x y. &0 < x /\ x <= y ==> inv(y) <= inv(x)`,
  ("@binding:real.ml:1024:4:REAL_LE_INV2:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) [1]
proof
  !(y:real) (x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool) ((real_inv:real->real) (y:real))
          ((real_inv:real->real) (x:real)) [2]
  proof
    let y x be real;
    (x:real) = (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        ((real_lt:real->real->bool) (x:real) (y:real) \/
         (x:real) = (y:real))
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) \/
        (real_inv:real->real) (y:real) = (real_inv:real->real) (x:real) [3]
    proof
      assume (x:real) = (y:real) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((x:real) = (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        ((real_lt:real->real->bool) (x:real) (y:real) \/
         (x:real) = (y:real))
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) \/
        (real_inv:real->real) (y:real) = (real_inv:real->real) (x:real) [5]
    proof
      assume ~((x:real) = (y:real)) [6];
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
          ((real_inv:real->real) (x:real)) \/
          (real_inv:real->real) (y:real) =
          (real_inv:real->real) (x:real) [7]
      proof
        assume (real_lt:real->real->bool) (x:real) (y:real) [8];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [9];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) (x:real) (y:real) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,9,8;
        (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV2),6,9,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),6,9,8,11;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
          ((real_inv:real->real) (x:real)) \/
          (real_inv:real->real) (y:real) =
          (real_inv:real->real) (x:real) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,12;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    ((real_lt:real->real->bool) (x:real) (y:real) \/
     (x:real) = (y:real))
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
        ((real_inv:real->real) (x:real)) \/
        (real_inv:real->real) (y:real) = (real_inv:real->real) (x:real) [13]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x:real = y")),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LT]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_LT_LINV = Miz3_inline.prove
 (`!x y. &0 < y /\ inv y < x ==> inv x < y`,
  ("@binding:real.ml:1031:4:REAL_LT_LINV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
    (x:real)
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [1]
proof
  !(x:real) (y:real).
      (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
      (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
          (y:real) [2]
  proof
    let x y be real;
    assume (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
           (x:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (y:real))
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) (y:real)) [6];
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_inv:real->real) (y:real)) /\
       (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
       (x:real)
       ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
           ((real_inv:real->real) ((real_inv:real->real) (y:real))))
      ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
          (y:real) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "(inv y:real)"; parse_term "x:real"] REAL_LT_INV2)),4,3,6,7;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_inv:real->real) (y:real)))
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "y:real") REAL_LT_INV)),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LT_RINV = Miz3_inline.prove
 (`!x y. &0 < x /\ x < inv y ==> y < inv x`,
  ("@binding:real.ml:1038:4:REAL_LT_RINV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_inv:real->real) (y:real))
    ==> (real_lt:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [1]
proof
  !(y:real) (x:real).
      (real_lt:real->real->bool) (x:real)
      ((real_inv:real->real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_lt:real->real->bool) (y:real)
          ((real_inv:real->real) (x:real)) [2]
  proof
    let y x be real;
    assume (real_lt:real->real->bool) (x:real)
           ((real_inv:real->real) (y:real)) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real))
    ==> (real_lt:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) (x:real)) [6];
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (x:real)
       ((real_inv:real->real) (y:real))
       ==> (real_lt:real->real->bool)
           ((real_inv:real->real) ((real_inv:real->real) (y:real)))
           ((real_inv:real->real) (x:real)))
      ==> (real_lt:real->real->bool) (y:real)
          ((real_inv:real->real) (x:real)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "x:real"; parse_term "inv y:real"] REAL_LT_INV2)),4,3,6,7;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_inv:real->real) (x:real)))
    ==> (real_lt:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "x:real") REAL_LT_INV)),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_LINV = Miz3_inline.prove
 (`!x y. &0 < y /\ inv y <= x ==> inv x <= y`,
  ("@binding:real.ml:1045:4:REAL_LE_LINV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) ((real_inv:real->real) (y:real))
    (x:real)
    ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [1]
proof
  !(x:real) (y:real).
      (real_le:real->real->bool) ((real_inv:real->real) (y:real))
      (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
          (y:real) [2]
  proof
    let x y be real;
    assume (real_le:real->real->bool) ((real_inv:real->real) (y:real))
           (x:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (y:real))
    ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) (y:real)) [6];
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_inv:real->real) (y:real)) /\
       (real_le:real->real->bool) ((real_inv:real->real) (y:real))
       (x:real)
       ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
           ((real_inv:real->real) ((real_inv:real->real) (y:real))))
      ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
          (y:real) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "(inv y:real)"; parse_term "x:real"] REAL_LE_INV2)),4,3,6,7;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_inv:real->real) (y:real)))
    ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
        (y:real) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "y:real") REAL_LT_INV)),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_RINV = Miz3_inline.prove
 (`!x y. &0 < x /\ x <= inv y ==> y <= inv x`,
  ("@binding:real.ml:1052:4:REAL_LE_RINV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real)
    ((real_inv:real->real) (y:real))
    ==> (real_le:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [1]
proof
  !(y:real) (x:real).
      (real_le:real->real->bool) (x:real)
      ((real_inv:real->real) (y:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool) (y:real)
          ((real_inv:real->real) (x:real)) [2]
  proof
    let y x be real;
    assume (real_le:real->real->bool) (x:real)
           ((real_inv:real->real) (y:real)) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real) (x:real))
    ==> (real_le:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) (x:real)) [6];
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_le:real->real->bool) (x:real)
       ((real_inv:real->real) (y:real))
       ==> (real_le:real->real->bool)
           ((real_inv:real->real) ((real_inv:real->real) (y:real)))
           ((real_inv:real->real) (x:real)))
      ==> (real_le:real->real->bool) (y:real)
          ((real_inv:real->real) (x:real)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "x:real"; parse_term "inv y:real"] REAL_LE_INV2)),4,3,6,7;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_inv:real->real) (x:real)))
    ==> (real_le:real->real->bool) (y:real)
        ((real_inv:real->real) (x:real)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "x:real") REAL_LT_INV)),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_INV_LE_1 = Miz3_inline.prove
 (`!x. &1 <= x ==> inv(x) <= &1`,
  ("@binding:real.ml:1059:4:REAL_INV_LE_1:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (real_le:real->real->bool) ((real_inv:real->real) (x:real))
        ((real_of_num:num->real)1) [1]
proof
  let x be real;
  assume (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_of_num:num->real)1) /\
  (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LT_01]),2;
  (real_le:real->real->bool) ((real_inv:real->real) (x:real))
  ((real_inv:real->real) ((real_of_num:num->real)1)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_INV2),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_1]),2,4;
|miz}));;

let REAL_INV_1_LE = Miz3_inline.prove
 (`!x. &0 < x /\ x <= &1 ==> &1 <= inv(x)`,
  ("@binding:real.ml:1064:4:REAL_INV_1_LE:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_inv:real->real) (x:real)) [1]
proof
  !(x:real).
      (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_inv:real->real) (x:real)) [2]
  proof
    let x be real;
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_LT_01]),4,3;
    (real_le:real->real->bool)
    ((real_inv:real->real) ((real_of_num:num->real)1))
    ((real_inv:real->real) (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_1]),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_INV_LT_1 = Miz3_inline.prove
 (`!x. &1 < x ==> inv(x) < &1`,
  ("@binding:real.ml:1069:4:REAL_INV_LT_1:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
        ((real_of_num:num->real)1) [1]
proof
  let x be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_LT_01]),2;
  (real_lt:real->real->bool) ((real_inv:real->real) (x:real))
  ((real_inv:real->real) ((real_of_num:num->real)1)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_INV2),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_1]),2,4;
|miz}));;

let REAL_INV_1_LT = Miz3_inline.prove
 (`!x. &0 < x /\ x < &1 ==> &1 < inv(x)`,
  ("@binding:real.ml:1074:4:REAL_INV_1_LT:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_inv:real->real) (x:real)) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_inv:real->real) (x:real)) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_LT_01]),4,3;
    (real_lt:real->real->bool)
    ((real_inv:real->real) ((real_of_num:num->real)1))
    ((real_inv:real->real) (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_INV2),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_1]),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_SUB_INV = Miz3_inline.prove
 (`!x y. ~(x = &0) /\ ~(y = &0) ==> (inv(x) - inv(y) = (y - x) / (x * y))`,
  ("@binding:real.ml:1079:4:REAL_SUB_INV:0", {miz|!(x:real) (y:real).
    ~((x:real) = (real_of_num:num->real)0) /\
    ~((y:real) = (real_of_num:num->real)0)
    ==> (real_sub:real->real->real) ((real_inv:real->real) (x:real))
        ((real_inv:real->real) (y:real)) =
        (real_div:real->real->real)
        ((real_sub:real->real->real) (y:real) (x:real))
        ((real_mul:real->real->real) (x:real) (y:real)) [1]
proof
  !(x:real) (y:real).
      ~((x:real) = (real_of_num:num->real)0) /\
      ~((y:real) = (real_of_num:num->real)0)
      ==> (real_sub:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) (y:real)
          ((real_div:real->real->real) ((real_inv:real->real) (x:real))
          (y:real)))
          ((real_inv:real->real) (y:real)) [2]
    by SIMP_TAC [REAL_DIV_LMUL];
  !(x:real) (y:real).
      ~((x:real) = (real_of_num:num->real)0) /\
      ~((y:real) = (real_of_num:num->real)0)
      ==> (real_sub:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) (y:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real))))
          ((real_inv:real->real) (y:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_div]),2;
  !(x:real) (y:real).
      ~((x:real) = (real_of_num:num->real)0) /\
      ~((y:real) = (real_of_num:num->real)0)
      ==> (real_sub:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) (y:real)
           ((real_inv:real->real) (x:real)))
          ((real_inv:real->real) (y:real)))
          ((real_inv:real->real) (y:real)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),3;
  !(x:real) (y:real).
      ~((x:real) = (real_of_num:num->real)0) /\
      ~((y:real) = (real_of_num:num->real)0)
      ==> (real_sub:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real)) =
          (real_sub:real->real->real)
          ((real_mul:real->real->real) (y:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real))))
          ((real_mul:real->real->real) (x:real)
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          ((real_inv:real->real) (y:real)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_SUB_RDISTRIB; REAL_INV_MUL]),5;
|miz}));;

let REAL_DOWN = Miz3_inline.prove
 (`!d. &0 < d ==> ?e. &0 < e /\ e < d`,
  ("@binding:real.ml:1086:4:REAL_DOWN:0", {miz|!(d:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (real_lt:real->real->bool) (e:real) (d:real)) [1]
proof
  let d be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_of_num:num->real)2)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2)) /\
      (real_lt:real->real->bool)
      ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2))
      (d:real) [3]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_num:num->real)2) [4];
    (real_mul:real->real->real)
    ((real_inv:real->real) ((real_of_num:num->real)2))
    ((real_of_num:num->real)2) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) (d:real)
        ((real_of_num:num->real)2)) /\
        (real_lt:real->real->bool)
        ((real_div:real->real->real) (d:real)
        ((real_of_num:num->real)2))
        (d:real) [5]
    proof
      assume (real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_of_num:num->real)2) =
             (real_of_num:num->real)1 [6];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2))
          (d:real) [7] by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,6;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2))
      (d:real) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < d")),2,4,6,7;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) (d:real)
       ((real_of_num:num->real)2))
      ((real_of_num:num->real)2)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC; REAL_MUL_RID]),2,4,6,8;
      ?(z:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (z:real) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          (z:real))
          ((real_mul:real->real->real)
           ((real_div:real->real->real) (d:real)
           ((real_of_num:num->real)2))
          (z:real)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2")),2,4,6,9;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),2,4,6,10;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real)
      ==> (real_lt:real->real->bool) (d:real)
          ((real_mul:real->real->real) (d:real)
          ((real_of_num:num->real)2)) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,6;
      (real_lt:real->real->bool) (d:real)
      ((real_mul:real->real->real) (d:real) ((real_of_num:num->real)2)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < d")),2,4,6,12;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)2) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) (d:real)
       ((real_of_num:num->real)2))
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real) (d:real) ((real_of_num:num->real)2)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC; REAL_MUL_RID]),2,4,6,13;
      ?(z:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (z:real) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) (d:real)
           ((real_of_num:num->real)2))
          (z:real))
          ((real_mul:real->real->real) (d:real) (z:real)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2")),2,4,6,14;
      (real_lt:real->real->bool)
      ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2))
      (d:real) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),2,4,6,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,4,6,11,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC (MATCH_MP REAL_MUL_LINV (REAL_ARITH (parse_term "~(&2 = &0)")))),2,4,5;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2)) /\
  (real_lt:real->real->bool)
  ((real_div:real->real->real) (d:real) ((real_of_num:num->real)2))
  (d:real) [17]
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (REAL_ARITH (parse_term "&0 < &2"))),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "d / &2")),2,17;
|miz}));;

let REAL_DOWN2 = Miz3_inline.prove
 (`!d1 d2. &0 < d1 /\ &0 < d2 ==> ?e. &0 < e /\ e < d1 /\ e < d2`,
  ("@binding:real.ml:1095:4:REAL_DOWN2:0", {miz|!(d1:real) (d2:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d1:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (d2:real)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (real_lt:real->real->bool) (e:real) (d1:real) /\
             (real_lt:real->real->bool) (e:real) (d2:real)) [1]
proof
  let d1 d2 be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (d2:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (d1:real)
  ==> (?(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) /\
           (real_lt:real->real->bool) (e:real) (d1:real) /\
           (real_lt:real->real->bool) (e:real) (d2:real)) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d2:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d1:real) [4];
    (real_le:real->real->bool) (d1:real) (d2:real)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (real_lt:real->real->bool) (e:real) (d1:real) /\
             (real_lt:real->real->bool) (e:real) (d2:real)) [5]
    proof
      assume (real_le:real->real->bool) (d1:real) (d2:real) [6];
      !(e:real).
          (real_lt:real->real->bool) (e:real) (d1:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
          ==> (?(e':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e':real) /\
                   (real_lt:real->real->bool) (e':real) (d1:real) /\
                   (real_lt:real->real->bool) (e':real) (d2:real)) [7]
      proof
        let e be real;
        assume (real_lt:real->real->bool) (e:real) (d1:real) [8];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) [9];
        (real_lt:real->real->bool) (e:real) (d1:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
        (real_le:real->real->bool) (d1:real) (d2:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d2:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d1:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) /\
            (real_lt:real->real->bool) (e:real) (d1:real) /\
            (real_lt:real->real->bool) (e:real) (d2:real) [10]
          by REAL_ARITH_TAC;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
        (real_lt:real->real->bool) (e:real) (d1:real) /\
        (real_lt:real->real->bool) (e:real) (d2:real) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,6,9,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "e:real")),4,3,6,9,8,11;
      (?(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) /\
           (real_lt:real->real->bool) (e:real) (d1:real))
      ==> (?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (real_lt:real->real->bool) (e:real) (d1:real) /\
               (real_lt:real->real->bool) (e:real) (d2:real)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real") STRIP_ASSUME_TAC)),4,3,6,7;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d1:real)
       ==> (?(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real) /\
                (real_lt:real->real->bool) (e:real) (d1:real)))
      ==> (?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (real_lt:real->real->bool) (e:real) (d1:real) /\
               (real_lt:real->real->bool) (e:real) (d2:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "d1:real") REAL_DOWN)),4,3,6,13;
    (real_le:real->real->bool) (d2:real) (d1:real)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (real_lt:real->real->bool) (e:real) (d1:real) /\
             (real_lt:real->real->bool) (e:real) (d2:real)) [14]
    proof
      assume (real_le:real->real->bool) (d2:real) (d1:real) [15];
      !(e:real).
          (real_lt:real->real->bool) (e:real) (d2:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
          ==> (?(e':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e':real) /\
                   (real_lt:real->real->bool) (e':real) (d1:real) /\
                   (real_lt:real->real->bool) (e':real) (d2:real)) [16]
      proof
        let e be real;
        assume (real_lt:real->real->bool) (e:real) (d2:real) [17];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) [18];
        (real_lt:real->real->bool) (e:real) (d2:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
        (real_le:real->real->bool) (d2:real) (d1:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d2:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d1:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) /\
            (real_lt:real->real->bool) (e:real) (d1:real) /\
            (real_lt:real->real->bool) (e:real) (d2:real) [19]
          by REAL_ARITH_TAC;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
        (real_lt:real->real->bool) (e:real) (d1:real) /\
        (real_lt:real->real->bool) (e:real) (d2:real) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,15,18,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "e:real")),4,3,15,18,17,20;
      (?(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) /\
           (real_lt:real->real->bool) (e:real) (d2:real))
      ==> (?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (real_lt:real->real->bool) (e:real) (d1:real) /\
               (real_lt:real->real->bool) (e:real) (d2:real)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:real") STRIP_ASSUME_TAC)),4,3,15,16;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (d2:real)
       ==> (?(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real) /\
                (real_lt:real->real->bool) (e:real) (d2:real)))
      ==> (?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (real_lt:real->real->bool) (e:real) (d1:real) /\
               (real_lt:real->real->bool) (e:real) (d2:real)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,15,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "d2:real") REAL_DOWN)),4,3,15,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC
  (SPECL [parse_term "d1:real"; parse_term "d2:real"] REAL_LE_TOTAL)),4,3,5,14;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let REAL_POW_LE2 = Miz3_inline.prove
 (`!n x y. &0 <= x /\ x <= y ==> x pow n <= y pow n`,
  ("@binding:real.ml:1107:4:REAL_POW_LE2:0", {miz|!(n:num) (x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [1]
proof
  !(x:real) (y:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool)
          ((real_pow:real->num->real) (x:real) 0)
          ((real_pow:real->num->real) (y:real) 0) [2]
    by REWRITE_TAC [real_pow; REAL_LE_REFL];
  !(n:num).
      (!(x:real) (y:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_le:real->real->bool) (x:real) (y:real)
           ==> (real_le:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               ((real_pow:real->num->real) (y:real) (n:num)))
      ==> (!(x:real) (y:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_le:real->real->bool) (x:real) (y:real)
               ==> (real_le:real->real->bool)
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (n:num)))
                   ((real_pow:real->num->real) (y:real)
                   ((SUC:num->num) (n:num)))) [3]
  proof
    let n be num;
    assume !(x:real) (y:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_le:real->real->bool) (x:real) (y:real)
               ==> (real_le:real->real->bool)
                   ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)) [4];
    !(x:real) (y:real).
        (real_le:real->real->bool) (x:real) (y:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))) [5]
    proof
      let x y be real;
      assume (real_le:real->real->bool) (x:real) (y:real) [6];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [7];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),4,7,6,7;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real) (y:real) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,7,6;
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (y:real) (n:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,6,9;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num)) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (y:real) (n:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,6,8,10;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real) (y:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (n:num)) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (y:real) (n:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),4,7,6,12;
    !(x:real) (y:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real) (y:real)
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow; REAL_LE_REFL]),4,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_LE_1 = Miz3_inline.prove
 (`!n x. &1 <= x ==> &1 <= x pow n`,
  ("@binding:real.ml:1115:4:REAL_POW_LE_1:0", {miz|!(n:num) (x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  !(x:real) (n:num).
      (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) (n:num)) [2]
  proof
    let x be real;
    let n be num;
    assume (real_le:real->real->bool) ((real_of_num:num->real)1)
           (x:real) [3];
    ((real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_of_num:num->real)1) /\
     (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real)
     ==> (real_le:real->real->bool)
         ((real_pow:real->num->real) ((real_of_num:num->real)1)
         (n:num))
         ((real_pow:real->num->real) (x:real) (n:num)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (n:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POS]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "&1"; parse_term "x:real"]
     REAL_POW_LE2)),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_1_LE = Miz3_inline.prove
 (`!n x. &0 <= x /\ x <= &1 ==> x pow n <= &1`,
  ("@binding:real.ml:1121:4:REAL_POW_1_LE:0", {miz|!(n:num) (x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)1) [1]
proof
  !(x:real) (n:num).
      (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_of_num:num->real)1) [2]
  proof
    let x be real;
    let n be num;
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1)
     ==> (real_le:real->real->bool)
         ((real_pow:real->num->real) (x:real) (n:num))
         ((real_pow:real->num->real) ((real_of_num:num->real)1)
         (n:num)))
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "x:real"; parse_term "&1"]
     REAL_POW_LE2)),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_MONO = Miz3_inline.prove
 (`!m n x. &1 <= x /\ m <= n ==> x pow m <= x pow n`,
  ("@binding:real.ml:1127:4:REAL_POW_MONO:0", {miz|!(m:num) (n:num) (x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real) /\
    (m:num) <= (n:num)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let m n be num;
  let x be real;
  (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real)
  ==> (?(d:num). (n:num) = (m:num) + (d:num))
  ==> (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)1)
           (x:real) [3];
    !(d:num).
        (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) ((m:num) + (d:num))) [4]
    proof
      let d be num;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) (m:num)) [5]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_POW_LE_1),3,3;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) (m:num)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_OF_NUM_LE; ARITH]),3,5;
      ?(y:real).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((real_pow:real->num->real) (x:real) (m:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1")),3,6;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (m:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),3,7;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) (d:num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_POW_LE_1),3,3;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (m:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) (d:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,8,9;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_of_num:num->real)1))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (d:num))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_LMUL),3,10;
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (d:num))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),3,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD]),3,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),3,4;
  (real_le:real->real->bool) ((real_of_num:num->real)1) (x:real) /\
  (?(d:num). (n:num) = (m:num) + (d:num))
  ==> (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS]),13;
|miz}));;

let REAL_POW_LT2 = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ &0 <= x /\ x < y ==> x pow n < y pow n`,
  ("@binding:real.ml:1140:4:REAL_POW_LT2:0", {miz|!(n:num) (x:real) (y:real).
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [1]
proof
  !(x:real) (y:real).
      ~(0 = 0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) 0)
          ((real_pow:real->num->real) (y:real) 0) [2]
    by REWRITE_TAC [NOT_SUC; real_pow];
  !(n:num).
      (!(x:real) (y:real).
           ~((n:num) = 0) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (x:real) (y:real)
           ==> (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               ((real_pow:real->num->real) (y:real) (n:num)))
      ==> (!(x:real) (y:real).
               ~((SUC:num->num) (n:num) = 0) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (x:real) (y:real)
               ==> (real_lt:real->real->bool)
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (n:num)))
                   ((real_pow:real->num->real) (y:real)
                   ((SUC:num->num) (n:num)))) [3]
  proof
    let n be num;
    assume !(x:real) (y:real).
               ~((n:num) = 0) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (x:real) (y:real)
               ==> (real_lt:real->real->bool)
                   ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)) [4];
    !(x:real) (y:real).
        (real_lt:real->real->bool) (x:real) (y:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))) [5]
    proof
      let x y be real;
      assume (real_lt:real->real->bool) (x:real) (y:real) [6];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [7];
      (n:num) = 0
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real)
          ((real_pow:real->num->real) (x:real) (n:num)))
          ((real_mul:real->real->real) (y:real)
          ((real_pow:real->num->real) (y:real) (n:num))) [8]
      proof
        assume (n:num) = 0 [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_RID]),4,7,6,9;
      ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real)
          ((real_pow:real->num->real) (x:real) (n:num)))
          ((real_mul:real->real->real) (y:real)
          ((real_pow:real->num->real) (y:real) (n:num))) [10]
      proof
        assume ~((n:num) = 0) [11];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),4,7,6,11,7;
        ~((n:num) = 0) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) (x:real) (y:real) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,6,11;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,6,11,13;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) /\
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,11,12,14;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) (x:real) (y:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (n:num)) /\
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,6,11,15;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (x:real) (n:num)))
        ((real_mul:real->real->real) (y:real)
        ((real_pow:real->num->real) (y:real) (n:num))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),4,7,6,11,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow; REAL_MUL_RID]),4,7,6,11,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),4,7,6,8,10;
    !(x:real) (y:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) (x:real) (y:real)
        ==> (real_lt:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; real_pow]),4,18;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_LT_1 = Miz3_inline.prove
 (`!n x. ~(n = 0) /\ &1 < x ==> &1 < x pow n`,
  ("@binding:real.ml:1148:4:REAL_POW_LT_1:0", {miz|!(n:num) (x:real).
    ~((n:num) = 0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  !(x:real) (n:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
      ==> ~((n:num) = 0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) (n:num)) [2]
  proof
    let x be real;
    let n be num;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (x:real) [3];
    assume ~((n:num) = 0) [4];
    (~((n:num) = 0) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_of_num:num->real)1) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
     ==> (real_lt:real->real->bool)
         ((real_pow:real->num->real) ((real_of_num:num->real)1)
         (n:num))
         ((real_pow:real->num->real) (x:real) (n:num)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) (n:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE; REAL_POS]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "&1"; parse_term "x:real"]
     REAL_POW_LT2)),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_1_LT = Miz3_inline.prove
 (`!n x. ~(n = 0) /\ &0 <= x /\ x < &1 ==> x pow n < &1`,
  ("@binding:real.ml:1154:4:REAL_POW_1_LT:0", {miz|!(n:num) (x:real).
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)1) [1]
proof
  !(x:real) (n:num).
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> ~((n:num) = 0)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_of_num:num->real)1) [2]
  proof
    let x be real;
    let n be num;
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    assume ~((n:num) = 0) [5];
    (~((n:num) = 0) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
     ==> (real_lt:real->real->bool)
         ((real_pow:real->num->real) (x:real) (n:num))
         ((real_pow:real->num->real) ((real_of_num:num->real)1)
         (n:num)))
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_of_num:num->real)1) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE]),5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "n:num"; parse_term "x:real"; parse_term "&1"]
     REAL_POW_LT2)),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_MONO_LT = Miz3_inline.prove
 (`!m n x. &1 < x /\ m < n ==> x pow m < x pow n`,
  ("@binding:real.ml:1160:4:REAL_POW_MONO_LT:0", {miz|!(m:num) (n:num) (x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) /\
    (m:num) < (n:num)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let m n be num;
  let x be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
  ==> (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))
  ==> (real_lt:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (x:real) [3];
    !(d:num).
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real)
        ((m:num) + (SUC:num->num) (d:num))) [4]
    proof
      let d be num;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_OF_NUM_LT; ARITH]),3;
      ?(y:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real) /\
          (real_lt:real->real->bool) (y:real) (x:real) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1")),3,5;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_TRANS),3,6;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (m:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_POW_LT),3,7;
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) (x:real)
      ((real_pow:real->num->real) (x:real) 0)) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_RID]),3;
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) ((SUC:num->num) 0)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [real_pow]),3,9;
      !(d:num).
          (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (d:num)))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) ((SUC:num->num) (d:num)))) [11]
      proof
        let d be num;
        assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (d:num))) [12];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num))) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_LE; ARITH]),3,12;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),3,12,13;
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID]),3,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [real_pow]),3,12,15;
      !(d:num).
          (real_lt:real->real->bool) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (d:num))) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,10,11;
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),3,16;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) (x:real) (m:num)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num))) [18]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,8,17;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_of_num:num->real)1))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num)))) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LT_LMUL),3,18;
      (real_lt:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) ((SUC:num->num) (d:num)))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),3,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD]),3,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC)),3,4;
  (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real) /\
  (?(d:num). (n:num) = (m:num) + (SUC:num->num) (d:num))
  ==> (real_lt:real->real->bool)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_EXISTS]),21;
|miz}));;

let REAL_POW_POW = Miz3_inline.prove
 (`!x m n. (x pow m) pow n = x pow (m * n)`,
  ("@binding:real.ml:1178:4:REAL_POW_POW:0", {miz|!(x:real) (m:num) (n:num).
    (real_pow:real->num->real)
    ((real_pow:real->num->real) (x:real) (m:num))
    (n:num) =
    (real_pow:real->num->real) (x:real) ((m:num) * (n:num)) [1]
proof
  let x be real;
  let m be num;
  (real_pow:real->num->real)
  ((real_pow:real->num->real) (x:real) (m:num))
  0 =
  (real_pow:real->num->real) (x:real) ((m:num) * 0) [2]
    by ASM_REWRITE_TAC [real_pow; MULT_CLAUSES; REAL_POW_ADD];
  !(n:num).
      (real_pow:real->num->real)
      ((real_pow:real->num->real) (x:real) (m:num))
      (n:num) =
      (real_pow:real->num->real) (x:real) ((m:num) * (n:num))
      ==> (real_pow:real->num->real)
          ((real_pow:real->num->real) (x:real) (m:num))
          ((SUC:num->num) (n:num)) =
          (real_pow:real->num->real) (x:real)
          ((m:num) * (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real)
           ((real_pow:real->num->real) (x:real) (m:num))
           (n:num) =
           (real_pow:real->num->real) (x:real) ((m:num) * (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; MULT_CLAUSES; REAL_POW_ADD]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_EQ_RCANCEL_IMP = Miz3_inline.prove
 (`!x y z. ~(z = &0) /\ (x * z = y * z) ==> (x = y)`,
  ("@binding:real.ml:1183:4:REAL_EQ_RCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    ~((z:real) = (real_of_num:num->real)0) /\
    (real_mul:real->real->real) (x:real) (z:real) =
    (real_mul:real->real->real) (y:real) (z:real)
    ==> (x:real) = (y:real) [1]
proof
  !(z:real) (x:real) (y:real).
      ~((z:real) = (real_of_num:num->real)0) /\
      (real_mul:real->real->real) (x:real) (z:real) =
      (real_mul:real->real->real) (y:real) (z:real)
      ==> (x:real) = (y:real) [2]
  proof
    let z x y be real;
    ~((z:real) = (real_of_num:num->real)0) /\
    ((real_sub:real->real->real) (x:real) (y:real) =
    (real_of_num:num->real)0 \/
    (z:real) = (real_of_num:num->real)0)
    ==> (real_sub:real->real->real) (x:real) (y:real) =
    (real_of_num:num->real)0 [3] by CONV_TAC TAUT;
    ~((real_sub:real->real->real) (z:real) ((real_of_num:num->real)0) =
      (real_of_num:num->real)0) /\
    (real_sub:real->real->real)
    ((real_mul:real->real->real) (x:real) (z:real))
    ((real_mul:real->real->real) (y:real) (z:real)) =
    (real_of_num:num->real)0
    ==> (real_sub:real->real->real) (x:real) (y:real) =
        (real_of_num:num->real)0 [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SUB_RZERO; GSYM REAL_SUB_RDISTRIB; REAL_ENTIRE]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_SUB_0]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_EQ_LCANCEL_IMP = Miz3_inline.prove
 (`!x y z. ~(z = &0) /\ (z * x = z * y) ==> (x = y)`,
  ("@binding:real.ml:1189:4:REAL_EQ_LCANCEL_IMP:0", {miz|!(x:real) (y:real) (z:real).
    ~((z:real) = (real_of_num:num->real)0) /\
    (real_mul:real->real->real) (z:real) (x:real) =
    (real_mul:real->real->real) (z:real) (y:real)
    ==> (x:real) = (y:real) [1]
proof
  !(x:real) (y:real) (z:real).
      ~((z:real) = (real_of_num:num->real)0) /\
      (real_mul:real->real->real) (x:real) (z:real) =
      (real_mul:real->real->real) (y:real) (z:real)
      ==> (x:real) = (y:real) [2]
    by MATCH_ACCEPT_TAC REAL_EQ_RCANCEL_IMP;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2;
|miz}));;

let REAL_LT_DIV = Miz3_inline.prove
 (`!x y. &0 < x /\ &0 < y ==> &0 < x / y`,
  ("@binding:real.ml:1193:4:REAL_LT_DIV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) (x:real) (y:real)) [1] by SIMP_TAC [REAL_LT_MUL; REAL_LT_INV_EQ; real_div];
|miz}));;

let REAL_LE_DIV = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y ==> &0 <= x / y`,
  ("@binding:real.ml:1197:4:REAL_LE_DIV:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) (x:real) (y:real)) [1] by SIMP_TAC [REAL_LE_MUL; REAL_LE_INV_EQ; real_div];
|miz}));;

let REAL_DIV_POW2 = Miz3_inline.prove
 (`!x m n. ~(x = &0)
           ==> (x pow m / x pow n = if n <= m then x pow (m - n)
                                    else inv(x pow (n - m)))`,
  ("@binding:real.ml:1201:4:REAL_DIV_POW2:0", {miz|!(x:real) (m:num) (n:num).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) =
        (if (n:num) <= (m:num)
         then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [1]
proof
  !(x:real) (n:num) (m:num).
      ~((x:real) = (real_of_num:num->real)0)
      ==> (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (m:num))
          ((real_pow:real->num->real) (x:real) (n:num)) =
          (if (n:num) <= (m:num)
           then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
           else (real_inv:real->real)
                ((real_pow:real->num->real) (x:real)
                ((n:num) - (m:num)))) [2]
  proof
    let x be real;
    let n m be num;
    assume ~((x:real) = (real_of_num:num->real)0) [3];
    (n:num) <= (m:num)
    ==> (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) =
        (real_pow:real->num->real) (x:real) ((m:num) - (n:num)) [4]
    proof
      assume (n:num) <= (m:num) [5];
      (real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) =
      (real_pow:real->num->real) (x:real) ((m:num) - (n:num)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_SUB]),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    ~((n:num) <= (m:num))
    ==> (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) =
        (real_inv:real->real)
        ((real_pow:real->num->real) (x:real) ((n:num) - (m:num))) [7]
    proof
      assume ~((n:num) <= (m:num)) [8];
      (m:num) <= (n:num)
      ==> (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (x:real) (m:num)) =
          (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_POW_SUB]),3;
      (m:num) < (n:num)
      ==> (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (x:real) (m:num)) =
          (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP LT_IMP_LE))),3,9;
      ~((n:num) <= (m:num))
      ==> (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (x:real) (m:num)) =
          (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LE]),3,10;
      (real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (x:real) (m:num)) =
      (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n:num <= m)")),3,8,11;
      (real_inv:real->real)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num))) =
      (real_pow:real->num->real) (x:real) ((n:num) - (m:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_INV_DIV]),3,8,12;
      (real_inv:real->real)
      ((real_inv:real->real)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)))) =
      (real_inv:real->real)
      ((real_pow:real->num->real) (x:real) ((n:num) - (m:num))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,8,13;
      (real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (m:num))
      ((real_pow:real->num->real) (x:real) (n:num)) =
      (real_inv:real->real)
      ((real_pow:real->num->real) (x:real) ((n:num) - (m:num))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV]),3,8,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,15;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_DIV_POW2_ALT = Miz3_inline.prove
 (`!x m n. ~(x = &0)
           ==> (x pow m / x pow n = if n < m then x pow (m - n)
                                    else inv(x pow (n - m)))`,
  ("@binding:real.ml:1213:4:REAL_DIV_POW2_ALT:0", {miz|!(x:real) (m:num) (n:num).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) =
        (if (n:num) < (m:num)
         then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [1]
proof
  !(x:real) (n:num) (m:num).
      ~((x:real) = (real_of_num:num->real)0)
      ==> (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (m:num))
          ((real_pow:real->num->real) (x:real) (n:num)) =
          (if (n:num) < (m:num)
           then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
           else (real_inv:real->real)
                ((real_pow:real->num->real) (x:real)
                ((n:num) - (m:num)))) [2]
  proof
    let x be real;
    let n m be num;
    assume ~((x:real) = (real_of_num:num->real)0) [3];
    (m:num) <= (n:num)
    ==> (real_inv:real->real)
        (if (m:num) <= (n:num)
         then (real_pow:real->num->real) (x:real) ((n:num) - (m:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((m:num) - (n:num)))) =
        (if ~((m:num) <= (n:num))
         then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [4]
    proof
      assume (m:num) <= (n:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),3,5;
    ~((m:num) <= (n:num))
    ==> (real_inv:real->real)
        (if (m:num) <= (n:num)
         then (real_pow:real->num->real) (x:real) ((n:num) - (m:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((m:num) - (n:num)))) =
        (if ~((m:num) <= (n:num))
         then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
         else (real_inv:real->real)
              ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [6]
    proof
      assume ~((m:num) <= (n:num)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_INV_INV]),3,7;
    (real_inv:real->real)
    (if (m:num) <= (n:num)
     then (real_pow:real->num->real) (x:real) ((n:num) - (m:num))
     else (real_inv:real->real)
          ((real_pow:real->num->real) (x:real) ((m:num) - (n:num)))) =
    (if ~((m:num) <= (n:num))
     then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
     else (real_inv:real->real)
          ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m <= n:num")),3,4,6;
    (real_inv:real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (n:num))
    ((real_pow:real->num->real) (x:real) (m:num))) =
    (if (n:num) < (m:num)
     then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
     else (real_inv:real->real)
          ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM NOT_LE; REAL_DIV_POW2]),3,8;
    (real_inv:real->real)
    ((real_inv:real->real)
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (m:num))
    ((real_pow:real->num->real) (x:real) (n:num)))) =
    (if (n:num) < (m:num)
     then (real_pow:real->num->real) (x:real) ((m:num) - (n:num))
     else (real_inv:real->real)
          ((real_pow:real->num->real) (x:real) ((n:num) - (m:num)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_INV_DIV]),3,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV]),3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LT_POW2 = Miz3_inline.prove
 (`!n. &0 < &2 pow n`,
  ("@binding:real.ml:1224:4:REAL_LT_POW2:0", {miz|!(n:num).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [1] by SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
|miz}));;

let REAL_LE_POW2 = Miz3_inline.prove
 (`!n. &1 <= &2 pow n`,
  ("@binding:real.ml:1228:4:REAL_LE_POW2:0", {miz|!(n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [1]
proof
  let n be num;
  (real_le:real->real->bool) ((real_of_num:num->real)1)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) 0) [2]
    by REWRITE_TAC [real_pow; REAL_LE_REFL];
  (real_le:real->real->bool) ((real_of_num:num->real)1)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) 0) /\
  (real_le:real->real->bool)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) 0)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_POW_MONO; LE_0; REAL_OF_NUM_LE; ARITH]),2;
  ?(y:real).
      (real_le:real->real->bool) ((real_of_num:num->real)1) (y:real) /\
      (real_le:real->real->bool) (y:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&2 pow 0")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_TRANS),4;
|miz}));;

let REAL_POW2_ABS = Miz3_inline.prove
 (`!x. abs(x) pow 2 = x pow 2`,
  ("@binding:real.ml:1234:4:REAL_POW2_ABS:0", {miz|!(x:real).
    (real_pow:real->num->real) ((real_abs:real->real) (x:real)) 2 =
    (real_pow:real->num->real) (x:real) 2 [1]
proof
  let x be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_pow:real->num->real) (x:real) 2 =
      (real_pow:real->num->real) (x:real) 2 [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_POW_NEG; ARITH_EVEN]),3;
  ~(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_pow:real->num->real) ((real_neg:real->real) (x:real)) 2 =
      (real_pow:real->num->real) (x:real) 2 [4]
  proof
    assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_POW_NEG; ARITH_EVEN]),5;
  (real_pow:real->num->real)
  (if (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (x:real)
   else (real_neg:real->real) (x:real))
  2 =
  (real_pow:real->num->real) (x:real) 2 [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),6;
|miz}));;

let REAL_LE_SQUARE_ABS = Miz3_inline.prove
 (`!x y. abs(x) <= abs(y) <=> x pow 2 <= y pow 2`,
  ("@binding:real.ml:1239:4:REAL_LE_SQUARE_ABS:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) =
    (real_le:real->real->bool) ((real_pow:real->num->real) (x:real) 2)
    ((real_pow:real->num->real) (y:real) 2) [1]
proof
  let x y be real;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_abs:real->real) (y:real)) =
  (real_le:real->real->bool)
  ((real_pow:real->num->real) ((real_abs:real->real) (x:real)) 2)
  ((real_pow:real->num->real) ((real_abs:real->real) (y:real)) 2) [2] by MESON_TAC
  [REAL_POW_LE2;
  REAL_ABS_POS;
  NUM_EQ_CONV (parse_term "2 = 0");
  REAL_POW_LT2;
  REAL_NOT_LE];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS]),2;
|miz}));;

let REAL_LT_SQUARE_ABS = Miz3_inline.prove
 (`!x y. abs(x) < abs(y) <=> x pow 2 < y pow 2`,
  ("@binding:real.ml:1245:4:REAL_LT_SQUARE_ABS:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) =
    (real_lt:real->real->bool) ((real_pow:real->num->real) (x:real) 2)
    ((real_pow:real->num->real) (y:real) 2) [1] by REWRITE_TAC [GSYM REAL_NOT_LE; REAL_LE_SQUARE_ABS];
|miz}));;

let REAL_EQ_SQUARE_ABS = Miz3_inline.prove
 (`!x y. abs x = abs y <=> x pow 2 = y pow 2`,
  ("@binding:real.ml:1249:4:REAL_EQ_SQUARE_ABS:0", {miz|!(x:real) (y:real).
    ((real_abs:real->real) (x:real) = (real_abs:real->real) (y:real)) =
    (real_pow:real->num->real) (x:real) 2 =
    (real_pow:real->num->real) (y:real) 2 [1] by REWRITE_TAC [GSYM REAL_LE_ANTISYM; REAL_LE_SQUARE_ABS];
|miz}));;

let REAL_LE_POW_2 = Miz3_inline.prove
 (`!x. &0 <= x pow 2`,
  ("@binding:real.ml:1253:4:REAL_LE_POW_2:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) 2) [1] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE];
|miz}));;

let REAL_LT_POW_2 = Miz3_inline.prove
 (`!x. &0 < x pow 2 <=> ~(x = &0)`,
  ("@binding:real.ml:1257:4:REAL_LT_POW_2:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) (x:real) 2) =
    ~((x:real) = (real_of_num:num->real)0) [1]
proof
  !(x:real).
      ~((real_pow:real->num->real) (x:real) 2 =
        (real_of_num:num->real)0) =
      ~((x:real) = (real_of_num:num->real)0) [2]
    by REWRITE_TAC [REAL_POW_EQ_0; ARITH];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_LE_POW_2; REAL_ARITH (parse_term "&0 < x <=> &0 <= x /\\ ~(x = &0)")]),2;
|miz}));;

let REAL_SOS_EQ_0 = Miz3_inline.prove
 (`!x y. x pow 2 + y pow 2 = &0 <=> x = &0 /\ y = &0`,
  ("@binding:real.ml:1262:4:REAL_SOS_EQ_0:0", {miz|!(x:real) (y:real).
    ((real_add:real->real->real)
     ((real_pow:real->num->real) (x:real) 2)
     ((real_pow:real->num->real) (y:real) 2) =
     (real_of_num:num->real)0) =
    ((x:real) = (real_of_num:num->real)0 /\
     (y:real) = (real_of_num:num->real)0) [1]
proof
  let x y be real;
  ((real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_mul:real->real->real) (x:real) (x:real)) /\
   (real_le:real->real->bool) ((real_of_num:num->real)0)
   ((real_mul:real->real->real) (y:real) (y:real))
   ==> (real_mul:real->real->real) (x:real) (x:real) =
       (real_of_num:num->real)0 /\
       (real_mul:real->real->real) (y:real) (y:real) =
       (real_of_num:num->real)0)
  ==> (x:real) = (real_of_num:num->real)0 /\
      (y:real) = (real_of_num:num->real)0 [2]
    by REWRITE_TAC [REAL_LE_SQUARE; REAL_ENTIRE];
  (real_add:real->real->real)
  ((real_mul:real->real->real) (x:real) (x:real))
  ((real_mul:real->real->real) (y:real) (y:real)) =
  (real_of_num:num->real)0
  ==> (x:real) = (real_of_num:num->real)0 /\
      (y:real) = (real_of_num:num->real)0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "x + y = &0 ==> &0 <= x /\\ &0 <= y ==> x = &0 /\\ y = &0"))))),2;
  (real_add:real->real->real) ((real_pow:real->num->real) (x:real) 2)
  ((real_pow:real->num->real) (y:real) 2) =
  (real_of_num:num->real)0
  ==> (x:real) = (real_of_num:num->real)0 /\
      (y:real) = (real_of_num:num->real)0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_LID]),3;
  (x:real) = (real_of_num:num->real)0 /\
  (y:real) = (real_of_num:num->real)0
  ==> (real_add:real->real->real)
      ((real_pow:real->num->real) (x:real) 2)
      ((real_pow:real->num->real) (y:real) 2) =
      (real_of_num:num->real)0 [5]
    by SIMP_TAC [REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_LID];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,5;
|miz}));;

let REAL_POW_ZERO = Miz3_inline.prove
 (`!n. &0 pow n = if n = 0 then &1 else &0`,
  ("@binding:real.ml:1270:4:REAL_POW_ZERO:0", {miz|!(n:num).
    (real_pow:real->num->real) ((real_of_num:num->real)0) (n:num) =
    (if (n:num) = 0
     then (real_of_num:num->real)1
     else (real_of_num:num->real)0) [1]
proof
  (real_pow:real->num->real) ((real_of_num:num->real)0) 0 =
  (if 0 = 0 then (real_of_num:num->real)1 else (real_of_num:num->real)0) [2]
    by REWRITE_TAC [real_pow; NOT_SUC; REAL_MUL_LZERO];
  !(n:num).
      (real_pow:real->num->real) ((real_of_num:num->real)0) (n:num) =
      (if (n:num) = 0
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0)
      ==> (real_pow:real->num->real) ((real_of_num:num->real)0)
          ((SUC:num->num) (n:num)) =
          (if (SUC:num->num) (n:num) = 0
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real) ((real_of_num:num->real)0)
           (n:num) =
           (if (n:num) = 0
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_pow; NOT_SUC; REAL_MUL_LZERO]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_MONO_INV = Miz3_inline.prove
 (`!m n x. &0 <= x /\ x <= &1 /\ n <= m ==> x pow m <= x pow n`,
  ("@binding:real.ml:1274:4:REAL_POW_MONO_INV:0", {miz|!(m:num) (n:num) (x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1) /\
    (n:num) <= (m:num)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  !(m:num) (n:num) (x:real).
      (n:num) <= (m:num)
      ==> (real_le:real->real->bool) (x:real)
          ((real_of_num:num->real)1)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool)
          ((real_pow:real->num->real) (x:real) (m:num))
          ((real_pow:real->num->real) (x:real) (n:num)) [2]
  proof
    let m n be num;
    let x be real;
    assume (n:num) <= (m:num) [3];
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [4];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [5];
    (x:real) = (real_of_num:num->real)0
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) [6]
    proof
      assume (x:real) = (real_of_num:num->real)0 [7];
      ~((n:num) = 0)
      ==> (m:num) = 0
      ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)0) [8]
      proof
        assume ~((n:num) = 0) [9];
        assume (m:num) = 0 [10];
        (n:num) <= (m:num)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
            ((real_of_num:num->real)0) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE]),5,4,7,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "n:num <= m")),5,4,3,7,10,9,11;
      (real_le:real->real->bool)
      (if (m:num) = 0
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0)
      (if (n:num) = 0
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (then_ COND_CASES_TAC (REWRITE_TAC [REAL_POS; REAL_LE_REFL]))),5,4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_ZERO]),5,4,3,7,12;
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (m:num))
        ((real_pow:real->num->real) (x:real) (n:num)) [13]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [14];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_LE]),5,4,3,14;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) (x:real)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_INV_EQ]),5,4,3,14,15;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT),5,4,3,14,16;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) (x:real) ((real_of_num:num->real)1) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_LE]),5,4,3,14;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_inv:real->real) (x:real)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INV_1_LE),5,4,3,14,18;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_inv:real->real) (x:real)) /\
      (n:num) <= (m:num) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,14,19;
      (real_le:real->real->bool)
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (n:num))
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (m:num)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO),5,4,3,14,20;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (n:num)) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (n:num))
      ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
      (m:num)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,14,17,21;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (n:num))) /\
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (n:num)))
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (m:num))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_INV]),5,4,3,14,22;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (m:num))))
      ((real_inv:real->real)
      ((real_inv:real->real)
      ((real_pow:real->num->real) (x:real) (n:num)))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),5,4,3,14,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC BINOP_CONV [GSYM REAL_INV_INV]),5,4,3,14,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = &0")),5,4,3,6,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_LE2_REV = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ &0 <= y /\ x pow n <= y pow n ==> x <= y`,
  ("@binding:real.ml:1288:4:REAL_POW_LE2_REV:0", {miz|!(n:num) (x:real) (y:real).
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool)
    ((real_pow:real->num->real) (x:real) (n:num))
    ((real_pow:real->num->real) (y:real) (n:num))
    ==> (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_POW_LT2; REAL_NOT_LE];
|miz}));;

let REAL_POW_LT2_REV = Miz3_inline.prove
 (`!n x y. &0 <= y /\ x pow n < y pow n ==> x < y`,
  ("@binding:real.ml:1292:4:REAL_POW_LT2_REV:0", {miz|!(n:num) (x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) (x:real) (n:num))
    ((real_pow:real->num->real) (y:real) (n:num))
    ==> (real_lt:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_POW_LE2; REAL_NOT_LE];
|miz}));;

let REAL_POW_EQ = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ &0 <= x /\ &0 <= y /\ x pow n = y pow n ==> x = y`,
  ("@binding:real.ml:1296:4:REAL_POW_EQ:0", {miz|!(n:num) (x:real) (y:real).
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_pow:real->num->real) (y:real) (n:num)
    ==> (x:real) = (y:real) [1]
proof
  !(n:num) (x:real) (y:real).
      ~((n:num) = 0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (x:real) (n:num))
      ((real_pow:real->num->real) (y:real) (n:num)) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real) (y:real) (n:num))
      ((real_pow:real->num->real) (x:real) (n:num))
      ==> (real_le:real->real->bool) (x:real) (y:real) /\
          (real_le:real->real->bool) (y:real) (x:real) [2]
    by MESON_TAC [REAL_POW_LE2_REV];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM]),2;
|miz}));;

let REAL_POW_EQ_ABS = Miz3_inline.prove
 (`!n x y. ~(n = 0) /\ x pow n = y pow n ==> abs x = abs y`,
  ("@binding:real.ml:1300:4:REAL_POW_EQ_ABS:0", {miz|!(n:num) (x:real) (y:real).
    ~((n:num) = 0) /\
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_pow:real->num->real) (y:real) (n:num)
    ==> (real_abs:real->real) (x:real) = (real_abs:real->real) (y:real) [1]
proof
  !(n:num) (x:real) (y:real).
      (real_pow:real->num->real) (x:real) (n:num) =
      (real_pow:real->num->real) (y:real) (n:num)
      ==> ~((n:num) = 0)
      ==> (real_abs:real->real) (x:real) =
          (real_abs:real->real) (y:real) [2]
  proof
    let n be num;
    let x y be real;
    assume (real_pow:real->num->real) (x:real) (n:num) =
           (real_pow:real->num->real) (y:real) (n:num) [3];
    assume ~((n:num) = 0) [4];
    ~((n:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (y:real)) /\
    (real_pow:real->num->real) ((real_abs:real->real) (x:real)) (n:num) =
    (real_pow:real->num->real) ((real_abs:real->real) (y:real)) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS; GSYM REAL_ABS_POW]),4,3;
    ?(n:num).
        ~((n:num) = 0) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (y:real)) /\
        (real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num) =
        (real_pow:real->num->real) ((real_abs:real->real) (y:real))
        (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_POW_EQ),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_EQ_1_IMP = Miz3_inline.prove
 (`!x n. ~(n = 0) /\ x pow n = &1 ==> abs(x) = &1`,
  ("@binding:real.ml:1305:4:REAL_POW_EQ_1_IMP:0", {miz|!(x:real) (n:num).
    ~((n:num) = 0) /\
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_of_num:num->real)1
    ==> (real_abs:real->real) (x:real) = (real_of_num:num->real)1 [1]
proof
  !(n:num) (x:real).
      (real_pow:real->num->real) (x:real) (n:num) =
      (real_of_num:num->real)1
      ==> ~((n:num) = 0)
      ==> (real_abs:real->real) (x:real) = (real_of_num:num->real)1 [2]
  proof
    let n be num;
    let x be real;
    assume (real_pow:real->num->real) (x:real) (n:num) =
           (real_of_num:num->real)1 [3];
    assume ~((n:num) = 0) [4];
    ~((n:num) = 0) /\
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE]),4,3;
    ?(n:num).
        ~((n:num) = 0) /\
        (real_pow:real->num->real) (x:real) (n:num) =
        (real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "n:num")),4,3,5;
    (real_abs:real->real) (x:real) =
    (real_abs:real->real) ((real_of_num:num->real)1) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_POW_EQ_ABS),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ABS_NUM]),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_POW_EQ_1 = Miz3_inline.prove
 (`!x n. x pow n = &1 <=> abs(x) = &1 /\ (x < &0 ==> EVEN(n)) \/ n = 0`,
  ("@binding:real.ml:1311:4:REAL_POW_EQ_1:0", {miz|!(x:real) (n:num).
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_of_num:num->real)1) =
    ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
     ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num)) \/
     (n:num) = 0) [1]
proof
  let x be real;
  let n be num;
  (n:num) = 0
  ==> ((real_pow:real->num->real) (x:real) (n:num) =
       (real_of_num:num->real)1) =
      ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
       ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (EVEN:num->bool) (n:num)) \/
       (n:num) = 0) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow]),3;
  ~((n:num) = 0)
  ==> ((real_pow:real->num->real) (x:real) (n:num) =
       (real_of_num:num->real)1) =
      ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
       ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (EVEN:num->bool) (n:num)) \/
       (n:num) = 0) [4]
  proof
    assume ~((n:num) = 0) [5];
    (real_abs:real->real) (x:real) = (real_of_num:num->real)1
    ==> ((real_pow:real->num->real) (x:real) (n:num) =
         (real_of_num:num->real)1) =
        ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
         ((real_lt:real->real->bool) (x:real)
          ((real_of_num:num->real)0)
          ==> (EVEN:num->bool) (n:num))) [6]
    proof
      assume (real_abs:real->real) (x:real) = (real_of_num:num->real)1 [7];
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num) [8]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
      ((real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) =
       (real_of_num:num->real)1) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)1)
       ((real_of_num:num->real)0)
       ==> (EVEN:num->bool) (n:num)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_POW_NEG; REAL_POW_ONE]),5,8;
      (EVEN:num->bool) (n:num)
      ==> ((real_of_num:num->real)1 = (real_of_num:num->real)1) =
          ((real_lt:real->real->bool)
           ((real_neg:real->real) ((real_of_num:num->real)1))
           ((real_of_num:num->real)0)
           ==> (T:bool)) [10]
      proof
        assume (EVEN:num->bool) (n:num) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,11;
      ~(EVEN:num->bool) (n:num)
      ==> ((real_neg:real->real) ((real_of_num:num->real)1) =
           (real_of_num:num->real)1) =
          ((real_lt:real->real->bool)
           ((real_neg:real->real) ((real_of_num:num->real)1))
           ((real_of_num:num->real)0)
           ==> (F:bool)) [12]
      proof
        assume ~(EVEN:num->bool) (n:num) [13];
        ((real_neg:real->real) ((real_of_num:num->real)1) =
         (real_of_num:num->real)1) =
        ~(real_lt:real->real->bool)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((real_of_num:num->real)0) [14]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,13,14;
      ((if (EVEN:num->bool) (n:num)
        then (real_of_num:num->real)1
        else (real_neg:real->real) ((real_of_num:num->real)1)) =
       (real_of_num:num->real)1) =
      ((real_lt:real->real->bool)
       ((real_neg:real->real) ((real_of_num:num->real)1))
       ((real_of_num:num->real)0)
       ==> (EVEN:num->bool) (n:num)) [15]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT COND_CASES_TAC),5,10,12;
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
       (n:num) =
       (real_of_num:num->real)1) =
      ((real_lt:real->real->bool)
       ((real_neg:real->real) ((real_of_num:num->real)1))
       ((real_of_num:num->real)0)
       ==> (EVEN:num->bool) (n:num)) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_POW_NEG; REAL_POW_ONE]),5,15;
      ((real_pow:real->num->real) (x:real) (n:num) =
       (real_of_num:num->real)1) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
       ==> (EVEN:num->bool) (n:num)) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_X_ASSUM
  ((o) (DISJ_CASES_THEN SUBST1_TAC)
     (MATCH_MP (REAL_ARITH (parse_term "abs x = a ==> x = a \\/ x = --a"))))),5,7,9,16;
      ((real_pow:real->num->real) (x:real) (n:num) =
       (real_of_num:num->real)1) =
      ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
       ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (EVEN:num->bool) (n:num))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,7,17;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,7,18;
    ~((real_abs:real->real) (x:real) = (real_of_num:num->real)1)
    ==> ((real_pow:real->num->real) (x:real) (n:num) =
         (real_of_num:num->real)1) =
        ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
         ((real_lt:real->real->bool) (x:real)
          ((real_of_num:num->real)0)
          ==> (EVEN:num->bool) (n:num))) [19]
    proof
      assume ~((real_abs:real->real) (x:real) =
               (real_of_num:num->real)1) [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [REAL_POW_EQ_1_IMP]),5,20;
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_of_num:num->real)1) =
    ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
     ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (EVEN:num->bool) (n:num))) [21]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "abs(x) = &1")),5,6,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow]),5,21;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let REAL_POW_LT2_ODD = Miz3_inline.prove
 (`!n x y. x < y /\ ODD n ==> x pow n < y pow n`,
  ("@binding:real.ml:1323:4:REAL_POW_LT2_ODD:0", {miz|!(n:num) (x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real) /\
    (ODD:num->bool) (n:num)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [1]
proof
  !(x:real) (y:real) (n:num).
      (real_lt:real->real->bool) (x:real) (y:real) /\
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) [2]
  proof
    let x y be real;
    let n be num;
    (n:num) = 0
    ==> (real_lt:real->real->bool) (x:real) (y:real) /\
        (ODD:num->bool) (n:num)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),4;
    ~((n:num) = 0)
    ==> (real_lt:real->real->bool) (x:real) (y:real) /\
        (ODD:num->bool) (n:num)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) [7]
      proof
        assume (ODD:num->bool) (n:num) [8];
        assume (real_lt:real->real->bool) (x:real) (y:real) [9];
        (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)) [10]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (y:real) [11];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)) [12]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (x:real) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_LT2]),6,9,8,11,13;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real))
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)) [14]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_neg:real->real) (x:real)) [15];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real)
             ((real_neg:real->real) (x:real))
            (n:num)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (y:real) (n:num)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_LE; REAL_POW_LT]),6,9,8,11,15;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real)
            ((real_pow:real->num->real) (x:real) (n:num))) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (y:real) (n:num))
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (x:real) (n:num))
                ((real_pow:real->num->real) (y:real) (n:num)) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,9,8,11,15;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real)
             ((real_neg:real->real) (x:real))
            (n:num)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (y:real) (n:num))
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (x:real) (n:num))
                ((real_pow:real->num->real) (y:real) (n:num)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_NEG; GSYM NOT_ODD]),6,9,8,11,15,17;
            (real_lt:real->real->bool)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < --x pow n /\\ &0 <= y pow n") MP_TAC),6,9,8,11,15,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LT2]),6,9,8,11,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC (REAL_ARITH (parse_term "&0 <= x \\/ &0 < --x"))),6,9,8,11,12,14;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (y:real))
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)) [20]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((real_neg:real->real) (y:real)) [21];
          ~((n:num) = 0)
          ==> (real_lt:real->real->bool) (x:real) (y:real)
          ==> (ODD:num->bool) (n:num)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (y:real))
          ==> (real_lt:real->real->bool)
              ((real_neg:real->real) (y:real))
              ((real_neg:real->real) (x:real)) [22] by REAL_ARITH_TAC;
          (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
          ((real_neg:real->real) (x:real)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,9,8,21,22;
          ~((n:num) = 0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real)) /\
          (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
          ((real_neg:real->real) (x:real)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,8,21,23;
          (real_lt:real->real->bool)
          ((real_pow:real->num->real) ((real_neg:real->real) (y:real))
          (n:num))
          ((real_pow:real->num->real) ((real_neg:real->real) (x:real))
          (n:num)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),6,9,8,21,24;
          ~((n:num) = 0)
          ==> (real_lt:real->real->bool) (x:real) (y:real)
          ==> (ODD:num->bool) (n:num)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (y:real))
          ==> (real_lt:real->real->bool)
              ((real_neg:real->real)
              ((real_pow:real->num->real) (y:real) (n:num)))
              ((real_neg:real->real)
              ((real_pow:real->num->real) (x:real) (n:num)))
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)) [26]
            by REAL_ARITH_TAC;
          (real_lt:real->real->bool)
          ((real_neg:real->real)
          ((real_pow:real->num->real) (y:real) (n:num)))
          ((real_neg:real->real)
          ((real_pow:real->num->real) (x:real) (n:num)))
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,9,8,21,26;
          (real_lt:real->real->bool)
          ((real_pow:real->num->real) ((real_neg:real->real) (y:real))
          (n:num))
          ((real_pow:real->num->real) ((real_neg:real->real) (x:real))
          (n:num))
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_NEG; GSYM NOT_ODD]),6,9,8,21,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "--y pow n < --x pow n") MP_TAC),6,9,8,21,25,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_TAC (SPEC (parse_term "y:real") REAL_LE_NEGTOTAL)),6,9,8,10,20;
      (real_lt:real->real->bool) (x:real) (y:real) /\
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),6,29;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_POW_LE2_ODD = Miz3_inline.prove
 (`!n x y. x <= y /\ ODD n ==> x pow n <= y pow n`,
  ("@binding:real.ml:1338:4:REAL_POW_LE2_ODD:0", {miz|!(n:num) (x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real) /\
    (ODD:num->bool) (n:num)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) [1]
proof
  !(x:real) (y:real) (n:num).
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) \/
          (real_pow:real->num->real) (x:real) (n:num) =
          (real_pow:real->num->real) (y:real) (n:num) [2]
  proof
    let x y be real;
    let n be num;
    assume (ODD:num->bool) (n:num) [3];
    assume (real_lt:real->real->bool) (x:real) (y:real) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_LT2_ODD]),4,3;
  !(x:real) (y:real) (n:num).
      (ODD:num->bool) (n:num)
      ==> (x:real) = (y:real)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) \/
          (real_pow:real->num->real) (x:real) (n:num) =
          (real_pow:real->num->real) (y:real) (n:num) [5]
  proof
    let x y be real;
    let n be num;
    assume (ODD:num->bool) (n:num) [6];
    assume (x:real) = (y:real) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_LT2_ODD]),7,6;
  !(n:num) (x:real) (y:real).
      ((real_lt:real->real->bool) (x:real) (y:real) \/
       (x:real) = (y:real)) /\
      (ODD:num->bool) (n:num)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)) \/
          (real_pow:real->num->real) (x:real) (n:num) =
          (real_pow:real->num->real) (y:real) (n:num) [8]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LT]),8;
|miz}));;

let REAL_POW_LT2_ODD_EQ = Miz3_inline.prove
 (`!n x y. ODD n ==> (x pow n < y pow n <=> x < y)`,
  ("@binding:real.ml:1343:4:REAL_POW_LT2_ODD_EQ:0", {miz|!(n:num) (x:real) (y:real).
    (ODD:num->bool) (n:num)
    ==> (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) =
        (real_lt:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_POW_LT2_ODD; REAL_POW_LE2_ODD; REAL_NOT_LE];
|miz}));;

let REAL_POW_LE2_ODD_EQ = Miz3_inline.prove
 (`!n x y. ODD n ==> (x pow n <= y pow n <=> x <= y)`,
  ("@binding:real.ml:1347:4:REAL_POW_LE2_ODD_EQ:0", {miz|!(n:num) (x:real) (y:real).
    (ODD:num->bool) (n:num)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) (n:num))
        ((real_pow:real->num->real) (y:real) (n:num)) =
        (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_POW_LT2_ODD; REAL_POW_LE2_ODD; REAL_NOT_LE];
|miz}));;

let REAL_POW_EQ_ODD_EQ = Miz3_inline.prove
 (`!n x y. ODD n ==> (x pow n = y pow n <=> x = y)`,
  ("@binding:real.ml:1351:4:REAL_POW_EQ_ODD_EQ:0", {miz|!(n:num) (x:real) (y:real).
    (ODD:num->bool) (n:num)
    ==> ((real_pow:real->num->real) (x:real) (n:num) =
         (real_pow:real->num->real) (y:real) (n:num)) =
        (x:real) =
        (y:real) [1] by SIMP_TAC [GSYM REAL_LE_ANTISYM; REAL_POW_LE2_ODD_EQ];
|miz}));;

let REAL_POW_EQ_ODD = Miz3_inline.prove
 (`!n x y. ODD n /\ x pow n = y pow n ==> x = y`,
  ("@binding:real.ml:1355:4:REAL_POW_EQ_ODD:0", {miz|!(n:num) (x:real) (y:real).
    (ODD:num->bool) (n:num) /\
    (real_pow:real->num->real) (x:real) (n:num) =
    (real_pow:real->num->real) (y:real) (n:num)
    ==> (x:real) = (y:real) [1] by MESON_TAC [REAL_POW_EQ_ODD_EQ];
|miz}));;

let REAL_POW_EQ_EQ = Miz3_inline.prove
 (`!n x y. x pow n = y pow n <=>
           if EVEN n then n = 0 \/ abs x = abs y else x = y`,
  ("@binding:real.ml:1359:4:REAL_POW_EQ_EQ:0", {miz|!(n:num) (x:real) (y:real).
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_pow:real->num->real) (y:real) (n:num)) =
    (if (EVEN:num->bool) (n:num)
     then (n:num) = 0 \/
          (real_abs:real->real) (x:real) =
          (real_abs:real->real) (y:real)
     else (x:real) = (y:real)) [1]
proof
  let n be num;
  let x y be real;
  (n:num) = 0
  ==> ((real_pow:real->num->real) (x:real) (n:num) =
       (real_pow:real->num->real) (y:real) (n:num)) =
      (if (EVEN:num->bool) (n:num)
       then (n:num) = 0 \/
            (real_abs:real->real) (x:real) =
            (real_abs:real->real) (y:real)
       else (x:real) = (y:real)) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; ARITH]),3;
  ~((n:num) = 0)
  ==> ((real_pow:real->num->real) (x:real) (n:num) =
       (real_pow:real->num->real) (y:real) (n:num)) =
      (if (EVEN:num->bool) (n:num)
       then (n:num) = 0 \/
            (real_abs:real->real) (x:real) =
            (real_abs:real->real) (y:real)
       else (x:real) = (y:real)) [4]
  proof
    assume ~((n:num) = 0) [5];
    (EVEN:num->bool) (n:num)
    ==> ((real_pow:real->num->real) (x:real) (n:num) =
         (real_pow:real->num->real) (y:real) (n:num)) =
        (real_abs:real->real) (x:real) =
        (real_abs:real->real) (y:real) [6]
    proof
      assume (EVEN:num->bool) (n:num) [7];
      (real_pow:real->num->real) (x:real) (n:num) =
      (real_pow:real->num->real) (y:real) (n:num)
      ==> (real_abs:real->real) (x:real) =
          (real_abs:real->real) (y:real) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [REAL_POW_EQ_ABS]),5,7;
      (real_pow:real->num->real) (x:real) 2 =
      (real_pow:real->num->real) (y:real) 2
      ==> (real_pow:real->num->real) (x:real) (n:num) =
          (real_pow:real->num->real) (y:real) (n:num) [9]
      proof
        assume (real_pow:real->num->real) (x:real) 2 =
               (real_pow:real->num->real) (y:real) 2 [10];
        !(m:num).
            (real_pow:real->num->real) (x:real) (2 * (m:num)) =
            (real_pow:real->num->real) (y:real) (2 * (m:num)) [11]
        proof
          let m be num;
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM REAL_POW_POW]),5,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "m:num") SUBST1_TAC)
     (REWRITE_RULE [EVEN_EXISTS]))),5,7,10,11;
      (real_abs:real->real) (x:real) = (real_abs:real->real) (y:real)
      ==> (real_pow:real->num->real) (x:real) (n:num) =
          (real_pow:real->num->real) (y:real) (n:num) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_EQ_SQUARE_ABS]),5,7,9;
      ((real_pow:real->num->real) (x:real) (n:num) =
       (real_pow:real->num->real) (y:real) (n:num)) =
      (real_abs:real->real) (x:real) =
      (real_abs:real->real) (y:real) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),5,7,8,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_POW_EQ_ODD_EQ; GSYM NOT_EVEN]),5,7,13;
    ~(EVEN:num->bool) (n:num)
    ==> ((real_pow:real->num->real) (x:real) (n:num) =
         (real_pow:real->num->real) (y:real) (n:num)) =
        (x:real) =
        (y:real) [14]
    proof
      assume ~(EVEN:num->bool) (n:num) [15];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_EQ_ODD_EQ; GSYM NOT_EVEN]),5,15;
    ((real_pow:real->num->real) (x:real) (n:num) =
     (real_pow:real->num->real) (y:real) (n:num)) =
    (if (EVEN:num->bool) (n:num)
     then (real_abs:real->real) (x:real) =
          (real_abs:real->real) (y:real)
     else (x:real) = (y:real)) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow; ARITH]),5,16;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let REAL_EVENPOW_ABS = Miz3_inline.prove
 (`!x n. EVEN n ==> abs x pow n = x pow n`,
  ("@binding:real.ml:1370:4:REAL_EVENPOW_ABS:0", {miz|!(x:real) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (real_pow:real->num->real) ((real_abs:real->real) (x:real))
        (n:num) =
        (real_pow:real->num->real) (x:real) (n:num) [1] by SIMP_TAC [REAL_POW_EQ_EQ; REAL_ABS_ABS];
|miz}));;

let REAL_OF_NUM_MOD = Miz3_inline.prove
 (`!m n. &(m MOD n):real = &m - &(m DIV n) * &n`,
  ("@binding:real.ml:1374:4:REAL_OF_NUM_MOD:0", {miz|!(m:num) (n:num).
    (real_of_num:num->real)((m:num) MOD (n:num)) =
    (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((m:num) DIV (n:num)))
    ((real_of_num:num->real)(n:num))) [1]
proof
  let m n be num;
  (m:num) MOD (n:num) + (m:num) DIV (n:num) * (n:num) = (m:num) [2]
    by MESON_TAC [DIVISION_SIMP; ADD_SYM];
  (real_add:real->real->real)
  ((real_of_num:num->real)((m:num) MOD (n:num)))
  ((real_mul:real->real->real)
   ((real_of_num:num->real)((m:num) DIV (n:num)))
  ((real_of_num:num->real)(n:num))) =
  (real_of_num:num->real)(m:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_CLAUSES]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_EQ_SUB_LADD]),3;
|miz}));;

let REAL_OF_NUM_DIV = Miz3_inline.prove
 (`!m n. &(m DIV n):real = &m / &n - &(m MOD n) / &n`,
  ("@binding:real.ml:1380:4:REAL_OF_NUM_DIV:0", {miz|!(m:num) (n:num).
    (real_of_num:num->real)((m:num) DIV (n:num)) =
    (real_sub:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((m:num) MOD (n:num)))
    ((real_of_num:num->real)(n:num))) [1]
proof
  let m n be num;
  (n:num) = 0
  ==> (real_of_num:num->real)((m:num) DIV (n:num)) =
      (real_sub:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)))
      ((real_div:real->real->real)
       ((real_of_num:num->real)((m:num) MOD (n:num)))
      ((real_of_num:num->real)(n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [DIV_ZERO; real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_SUB_REFL]),3;
  ~((n:num) = 0)
  ==> (real_of_num:num->real)((m:num) DIV (n:num)) =
      (real_sub:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num)))
      ((real_div:real->real->real)
       ((real_of_num:num->real)((m:num) MOD (n:num)))
      ((real_of_num:num->real)(n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)((m:num) DIV (n:num))) =
    (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_sub:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)((m:num) DIV (n:num)))
    ((real_of_num:num->real)(n:num)))) [6]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
    (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)((m:num) DIV (n:num))) =
    (real_sub:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)((m:num) MOD (n:num))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_OF_NUM_MOD]),5,6;
    ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0) /\
    (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)((m:num) DIV (n:num))) =
    (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_sub:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
     ((real_of_num:num->real)(n:num)))
    ((real_div:real->real->real)
     ((real_of_num:num->real)((m:num) MOD (n:num)))
    ((real_of_num:num->real)(n:num)))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_SUB_LDISTRIB; REAL_DIV_LMUL; REAL_OF_NUM_EQ]),5,7;
    ?(z:real).
        ~((z:real) = (real_of_num:num->real)0) /\
        (real_mul:real->real->real) (z:real)
        ((real_of_num:num->real)((m:num) DIV (n:num))) =
        (real_mul:real->real->real) (z:real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
         ((real_of_num:num->real)(n:num)))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((m:num) MOD (n:num)))
        ((real_of_num:num->real)(n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&n:real")),5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_EQ_LCANCEL_IMP),5,9;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bounds on convex combinations.                                            *)
(* ------------------------------------------------------------------------- *)

let REAL_CONVEX_BOUND2_LT = Miz3_inline.prove
 (`!x y a u v. x < a /\ y < b /\ &0 <= u /\ &0 <= v /\ u + v = &1
               ==> u * x + v * y < u * a + v * b`,
  ("@binding:real.ml:1393:4:REAL_CONVEX_BOUND2_LT:0", {miz|parameter b be real;
!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_lt:real->real->bool) (x:real) (a:real) /\
    (real_lt:real->real->bool) (y:real) (b:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (a:real))
        ((real_mul:real->real->real) (v:real) (b:real))) [1]
proof
  !(x:real) (y:real) (u:real) (a:real) (v:real).
      (real_lt:real->real->bool) (x:real) (a:real) /\
      (real_lt:real->real->bool) (y:real) (b:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
      (real_add:real->real->real) (u:real) (v:real) =
      (real_of_num:num->real)1
      ==> (real_lt:real->real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (x:real))
          ((real_mul:real->real->real) (v:real) (y:real)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (a:real))
          ((real_mul:real->real->real) (v:real) (b:real))) [2]
  proof
    let x y u a v be real;
    (u:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) (x:real) (a:real) /\
        (real_lt:real->real->bool) (y:real) (b:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
        (real_add:real->real->real) (u:real) (v:real) =
        (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (a:real))
        ((real_mul:real->real->real) (v:real) (b:real))) [3]
    proof
      assume (u:real) = (real_of_num:num->real)0 [4];
      (v:real) = (real_of_num:num->real)1
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (v:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (y:real) (b:real)
      ==> (real_lt:real->real->bool) (x:real) (a:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (v:real) (y:real))
          ((real_mul:real->real->real) (v:real) (b:real)) [5]
      proof
        assume (v:real) = (real_of_num:num->real)1 [6];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (v:real) [7];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_of_num:num->real)0) [8];
        assume (real_lt:real->real->bool) (y:real) (b:real) [9];
        assume (real_lt:real->real->bool) (x:real) (a:real) [10];
        (u:real) = (real_of_num:num->real)0
        ==> (real_lt:real->real->bool) (x:real) (a:real)
        ==> (real_lt:real->real->bool) (y:real) (b:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (v:real)
        ==> (v:real) = (real_of_num:num->real)1
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (v:real) /\
            (real_lt:real->real->bool) (y:real) (b:real) [11]
          by REAL_ARITH_TAC;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
        (real_lt:real->real->bool) (y:real) (b:real) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,10,9,8,7,6,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),4,10,9,8,7,6,12;
      (real_lt:real->real->bool) (x:real) (a:real) /\
      (real_lt:real->real->bool) (y:real) (b:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
      (v:real) = (real_of_num:num->real)1
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (v:real) (y:real))
          ((real_mul:real->real->real) (v:real) (b:real)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_LID]),4,13;
    ~((u:real) = (real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (x:real) (a:real) /\
        (real_lt:real->real->bool) (y:real) (b:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
        (real_add:real->real->real) (u:real) (v:real) =
        (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (a:real))
        ((real_mul:real->real->real) (v:real) (b:real))) [14]
    proof
      assume ~((u:real) = (real_of_num:num->real)0) [15];
      (real_add:real->real->real) (u:real) (v:real) =
      (real_of_num:num->real)1
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (v:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (u:real)
      ==> (real_lt:real->real->bool) (y:real) (b:real)
      ==> (real_lt:real->real->bool) (x:real) (a:real)
      ==> (real_lt:real->real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (x:real))
          ((real_mul:real->real->real) (v:real) (y:real)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (a:real))
          ((real_mul:real->real->real) (v:real) (b:real))) [16]
      proof
        assume (real_add:real->real->real) (u:real) (v:real) =
               (real_of_num:num->real)1 [17];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (v:real) [18];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (u:real) [19];
        assume (real_lt:real->real->bool) (y:real) (b:real) [20];
        assume (real_lt:real->real->bool) (x:real) (a:real) [21];
        ~((u:real) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) (x:real) (a:real)
        ==> (real_lt:real->real->bool) (y:real) (b:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (u:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (v:real)
        ==> (real_add:real->real->real) (u:real) (v:real) =
            (real_of_num:num->real)1
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (u:real) /\
            (real_lt:real->real->bool) (x:real) (a:real) [22]
          by REAL_ARITH_TAC;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
        (real_lt:real->real->bool) (x:real) (a:real) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),15,21,20,19,18,17,22;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (u:real) (a:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),15,21,20,19,18,17,23;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (u:real) (a:real)) /\
        (real_le:real->real->bool)
        ((real_mul:real->real->real) (v:real) (y:real))
        ((real_mul:real->real->real) (v:real) (b:real)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LMUL; REAL_LT_IMP_LE]),15,21,20,19,18,17,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_ADD2),15,21,20,19,18,17,25;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),15,16;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "u = &0")),3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_CONVEX_BOUND2_LE = Miz3_inline.prove
 (`!x y a u v. x <= a /\ y <= b /\ &0 <= u /\ &0 <= v /\ u + v = &1
               ==> u * x + v * y <= u * a + v * b`,
  ("@binding:real.ml:1403:4:REAL_CONVEX_BOUND2_LE:0", {miz|parameter b be real;
!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_le:real->real->bool) (x:real) (a:real) /\
    (real_le:real->real->bool) (y:real) (b:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (a:real))
        ((real_mul:real->real->real) (v:real) (b:real))) [1]
proof
  !(x:real) (y:real) (u:real) (a:real) (v:real).
      (real_add:real->real->real) (u:real) (v:real) =
      (real_of_num:num->real)1
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (v:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (u:real)
      ==> (real_le:real->real->bool) (y:real) (b:real)
      ==> (real_le:real->real->bool) (x:real) (a:real)
      ==> (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (x:real))
          ((real_mul:real->real->real) (v:real) (y:real)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (u:real) (a:real))
          ((real_mul:real->real->real) (v:real) (b:real))) [2]
  proof
    let x y u a v be real;
    assume (real_add:real->real->real) (u:real) (v:real) =
           (real_of_num:num->real)1 [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (v:real) [4];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (u:real) [5];
    assume (real_le:real->real->bool) (y:real) (b:real) [6];
    assume (real_le:real->real->bool) (x:real) (a:real) [7];
    (real_le:real->real->bool) (x:real) (a:real)
    ==> (real_le:real->real->bool) (y:real) (b:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real)
    ==> (real_add:real->real->real) (u:real) (v:real) =
        (real_of_num:num->real)1
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
        (real_le:real->real->bool) (x:real) (a:real) [8]
      by REAL_ARITH_TAC;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) (x:real) (a:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,6,5,4,3,8;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (u:real) (x:real))
    ((real_mul:real->real->real) (u:real) (a:real)) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),7,6,5,4,3,9;
    (real_le:real->real->bool) (x:real) (a:real)
    ==> (real_le:real->real->bool) (y:real) (b:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real)
    ==> (real_add:real->real->real) (u:real) (v:real) =
        (real_of_num:num->real)1
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
        (real_le:real->real->bool) (y:real) (b:real) [11]
      by REAL_ARITH_TAC;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_le:real->real->bool) (y:real) (b:real) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,6,5,4,3,11;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (v:real) (y:real))
    ((real_mul:real->real->real) (v:real) (b:real)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),7,6,5,4,3,12;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (u:real) (x:real))
    ((real_mul:real->real->real) (u:real) (a:real)) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (v:real) (y:real))
    ((real_mul:real->real->real) (v:real) (b:real)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,10,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),7,6,5,4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_CONVEX_BOUND_LT = Miz3_inline.prove
 (`!x y a u v. x < a /\ y < a /\ &0 <= u /\ &0 <= v /\ (u + v = &1)
               ==> u * x + v * y < a`,
  ("@binding:real.ml:1410:4:REAL_CONVEX_BOUND_LT:0", {miz|!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_lt:real->real->bool) (x:real) (a:real) /\
    (real_lt:real->real->bool) (y:real) (a:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        (a:real) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LT;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

let REAL_CONVEX_BOUND_LE = Miz3_inline.prove
 (`!x y a u v. x <= a /\ y <= a /\ &0 <= u /\ &0 <= v /\ (u + v = &1)
               ==> u * x + v * y <= a`,
  ("@binding:real.ml:1416:4:REAL_CONVEX_BOUND_LE:0", {miz|!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_le:real->real->bool) (x:real) (a:real) /\
    (real_le:real->real->bool) (y:real) (a:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        (a:real) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LE;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

let REAL_CONVEX_BOUND_GT = Miz3_inline.prove
 (`!x y a u v.
        a < x /\ a < y /\ &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a < u * x + v * y`,
  ("@binding:real.ml:1422:4:REAL_CONVEX_BOUND_GT:0", {miz|!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_lt:real->real->bool) (a:real) (x:real) /\
    (real_lt:real->real->bool) (a:real) (y:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool) (a:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real))) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LT;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

let REAL_CONVEX_BOUND_GE = Miz3_inline.prove
 (`!x y a u v.
        a <= x /\ a <= y /\ &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a <= u * x + v * y`,
  ("@binding:real.ml:1429:4:REAL_CONVEX_BOUND_GE:0", {miz|!(x:real) (y:real) (a:real) (u:real) (v:real).
    (real_le:real->real->bool) (a:real) (x:real) /\
    (real_le:real->real->bool) (a:real) (y:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_le:real->real->bool) (a:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real))) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LE;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

let REAL_CONVEX_BOUNDS_LE = Miz3_inline.prove
 (`!x y a b u v.
        a <= x /\ x <= b /\ a <= y /\ y <= b /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a <= u * x + v * y /\ u * x + v * y <= b`,
  ("@binding:real.ml:1436:4:REAL_CONVEX_BOUNDS_LE:0", {miz|!(x:real) (y:real) (a:real) (b:real) (u:real) (v:real).
    (real_le:real->real->bool) (a:real) (x:real) /\
    (real_le:real->real->bool) (x:real) (b:real) /\
    (real_le:real->real->bool) (a:real) (y:real) /\
    (real_le:real->real->bool) (y:real) (b:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_le:real->real->bool) (a:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real))) /\
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        (b:real) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LE;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

let REAL_CONVEX_BOUNDS_LT = Miz3_inline.prove
 (`!x y a b u v.
        a < x /\ x < b /\ a < y /\ y < b /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> a < u * x + v * y /\ u * x + v * y < b`,
  ("@binding:real.ml:1444:4:REAL_CONVEX_BOUNDS_LT:0", {miz|!(x:real) (y:real) (a:real) (b:real) (u:real) (v:real).
    (real_lt:real->real->bool) (a:real) (x:real) /\
    (real_lt:real->real->bool) (x:real) (b:real) /\
    (real_lt:real->real->bool) (a:real) (y:real) /\
    (real_lt:real->real->bool) (y:real) (b:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (u:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (v:real) /\
    (real_add:real->real->real) (u:real) (v:real) =
    (real_of_num:num->real)1
    ==> (real_lt:real->real->bool) (a:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real))) /\
        (real_lt:real->real->bool)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (u:real) (x:real))
        ((real_mul:real->real->real) (v:real) (y:real)))
        (b:real) [1] by MESON_TAC
  [REAL_CONVEX_BOUND2_LT;
  MESON [REAL_MUL_LID; REAL_ADD_RDISTRIB]
    (parse_term "u + v = &1 ==> u * a + v * a = a")];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some basic forms of the Archimedian property.                             *)
(* ------------------------------------------------------------------------- *)

let REAL_ARCH_SIMPLE = Miz3_inline.prove
 (`!x. ?n. x <= &n`,
  ("@binding:real.ml:1456:4:REAL_ARCH_SIMPLE:0", {miz|!(x:real).
    ?(n:num).
        (real_le:real->real->bool) (x:real)
        ((real_of_num:num->real)(n:num)) [1]
proof
  ((?(x:real) (n:num). (x:real) = (real_of_num:num->real)(n:num)) /\
   (?(M:real).
        !(n:num).
            (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
            (M:real))
   ==> (?(M:real).
            (!(n:num).
                 (real_le:real->real->bool)
                 ((real_of_num:num->real)(n:num))
                 (M:real)) /\
            (!(M':real).
                 (!(n:num).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)(n:num))
                      (M':real))
                 ==> (real_le:real->real->bool) (M:real) (M':real))))
  ==> (!(x:real).
           ?(n:num).
               (real_le:real->real->bool) (x:real)
               ((real_of_num:num->real)(n:num))) [2] by MESON_TAC
  [REAL_LE_SUB_LADD;
  REAL_OF_NUM_ADD;
  REAL_LE_TOTAL;
  REAL_ARITH (parse_term "~(M <= M - &1)")];
  ((?(x:real).
        (\(y:real).
             ?(n:num). (y:real) = (real_of_num:num->real)(n:num))
        (x:real)) /\
   (?(M:real).
        !(x:real).
            (\(y:real).
                 ?(n:num). (y:real) = (real_of_num:num->real)(n:num))
            (x:real)
            ==> (real_le:real->real->bool) (x:real) (M:real))
   ==> (?(M:real).
            (!(x:real).
                 (\(y:real).
                      ?(n:num).
                          (y:real) = (real_of_num:num->real)(n:num))
                 (x:real)
                 ==> (real_le:real->real->bool) (x:real) (M:real)) /\
            (!(M':real).
                 (!(x:real).
                      (\(y:real).
                           ?(n:num).
                               (y:real) =
                               (real_of_num:num->real)(n:num))
                      (x:real)
                      ==> (real_le:real->real->bool) (x:real) (M':real))
                 ==> (real_le:real->real->bool) (M:real) (M':real))))
  ==> (!(x:real).
           ?(n:num).
               (real_le:real->real->bool) (x:real)
               ((real_of_num:num->real)(n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(!x. (?n. x = &n) ==> P x) <=> !n. P(&n)\"), (MESON_TAC [])) in\nREWRITE_TAC [lemma]"),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "\\y. ?n. y = &n") REAL_COMPLETE)),3;
|miz}));;

let REAL_ARCH_LT = Miz3_inline.prove
 (`!x. ?n. x < &n`,
  ("@binding:real.ml:1463:4:REAL_ARCH_LT:0", {miz|!(x:real).
    ?(n:num).
        (real_lt:real->real->bool) (x:real)
        ((real_of_num:num->real)(n:num)) [1] by MESON_TAC
  [REAL_ARCH_SIMPLE;
  REAL_OF_NUM_ADD;
  REAL_ARITH (parse_term "x <= n ==> x < n + &1")];
|miz}));;

let REAL_ARCH = Miz3_inline.prove
 (`!x. &0 < x ==> !y. ?n. y < &n * x`,
  ("@binding:real.ml:1468:4:REAL_ARCH:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (!(y:real).
             ?(n:num).
                 (real_lt:real->real->bool) (y:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 (x:real))) [1] by MESON_TAC [REAL_ARCH_LT; REAL_LT_LDIV_EQ];
|miz}));;

let REAL_ARCH_INV = Miz3_inline.prove
 (`!e. &0 < e <=> ?n. ~(n = 0) /\ &0 < inv(&n) /\ inv(&n) < e`,
  ("@binding:real.ml:1472:4:REAL_ARCH_INV:0", {miz|!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) =
    (?(n:num).
         ~((n:num) = 0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
         (real_lt:real->real->bool)
         ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
         (e:real)) [1]
proof
  let e be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
  ==> (?(n:num).
           ~((n:num) = 0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
           (real_lt:real->real->bool)
           ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
           (e:real)) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [3];
    !(n:num).
        (real_lt:real->real->bool) ((real_inv:real->real) (e:real))
        ((real_of_num:num->real)(n:num))
        ==> ~((n:num) = 0) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
            (real_lt:real->real->bool)
            ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
            (e:real) [4] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [REAL_LT_INV2;
  REAL_INV_INV;
  REAL_LT_INV_EQ;
  REAL_LT_TRANS;
  REAL_LT_ANTISYM]),3;
    (?(n:num).
         (real_lt:real->real->bool) ((real_inv:real->real) (e:real))
         ((real_of_num:num->real)(n:num)))
    ==> (?(n:num).
             ~((n:num) = 0) /\
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
             (real_lt:real->real->bool)
             ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
             (e:real)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "inv(e)") REAL_ARCH_LT)),3,5;
  (?(n:num).
       ~((n:num) = 0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
       (real_lt:real->real->bool)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
       (e:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [6]
    by MESON_TAC [REAL_LT_TRANS];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
|miz}));;

let REAL_POW_LBOUND = Miz3_inline.prove
 (`!x n. &0 <= x ==> &1 + &n * x <= (&1 + x) pow n`,
  ("@binding:real.ml:1480:4:REAL_POW_LBOUND:0", {miz|!(x:real) (n:num).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (x:real)))
        ((real_pow:real->num->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real))
        (n:num)) [1]
proof
  let x be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (!(n:num).
           (real_le:real->real->bool)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (x:real)))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (x:real))
           (n:num))) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)0) (x:real)))
    ((real_pow:real->num->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))
    0) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_pow; REAL_MUL_LZERO; REAL_ADD_RID; REAL_LE_REFL]),3;
    !(n:num).
        (real_le:real->real->bool)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (x:real)))
        ((real_pow:real->num->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real))
        (n:num))
        ==> (real_le:real->real->bool)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            (x:real)))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             (x:real))
            ((SUC:num->num) (n:num))) [5]
    proof
      let n be num;
      assume (real_le:real->real->bool)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             (x:real)))
             ((real_pow:real->num->real)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              (x:real))
             (n:num)) [6];
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      (x:real)))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      (x:real)))) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [REAL_LE_MUL;
  REAL_POS;
  REAL_ARITH
    (parse_term
       "&1 + (n + &1) * x <= (&1 + x) * (&1 + n * x) <=> &0 <= n * x * x")]),3,6;
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      (x:real)))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      (x:real)))) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      (x:real))))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      (n:num))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LMUL; REAL_ARITH (parse_term "&0 <= x ==> &0 <= &1 + x")]),3,6,7;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)1))
          (x:real)))
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real))
          (n:num))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(&1 + x) * (&1 + &n * x)")),3,6,8;
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1))
      (x:real)))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      (n:num))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),3,6,9;
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((SUC:num->num) (n:num)))
      (x:real)))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real))
      (n:num))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC]),3,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_pow; REAL_MUL_LZERO; REAL_ADD_RID; REAL_LE_REFL]),3,6,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let REAL_ARCH_POW = Miz3_inline.prove
 (`!x y. &1 < x ==> ?n. y < x pow n`,
  ("@binding:real.ml:1491:4:REAL_ARCH_POW:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
    ==> (?(n:num).
             (real_lt:real->real->bool) (y:real)
             ((real_pow:real->num->real) (x:real) (n:num))) [1]
proof
  !(y:real) (x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)1) (x:real)
      ==> (?(n:num).
               (real_lt:real->real->bool) (y:real)
               ((real_pow:real->num->real) (x:real) (n:num))) [2]
  proof
    let y x be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (x:real) [3];
    !(n:num).
        (real_lt:real->real->bool) (y:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_sub:real->real->real) (x:real)
        ((real_of_num:num->real)1)))
        ==> (real_lt:real->real->bool) (y:real)
            ((real_pow:real->num->real) (x:real) (n:num)) [4]
    proof
      let n be num;
      assume (real_lt:real->real->bool) (y:real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_sub:real->real->real) (x:real)
             ((real_of_num:num->real)1))) [5];
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))))
      ((real_pow:real->num->real) (x:real) (n:num)) [6] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [REAL_POW_LBOUND;
  REAL_SUB_ADD2;
  REAL_ARITH (parse_term "&1 < x ==> &0 <= x - &1")]),3,5;
      (real_lt:real->real->bool) (y:real)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1)))) /\
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))))
      ((real_pow:real->num->real) (x:real) (n:num)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "x < y ==> x < &1 + y")]),3,5,6;
      ?(y':real).
          (real_lt:real->real->bool) (y:real) (y':real) /\
          (real_le:real->real->bool) (y':real)
          ((real_pow:real->num->real) (x:real) (n:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&1 + &n * (x - &1)")),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),3,5,8;
    (?(n:num).
         (real_lt:real->real->bool) (y:real)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_sub:real->real->real) (x:real)
         ((real_of_num:num->real)1))))
    ==> (?(n:num).
             (real_lt:real->real->bool) (y:real)
             ((real_pow:real->num->real) (x:real) (n:num))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,4;
    (!(y':real).
         ?(n:num).
             (real_lt:real->real->bool) (y':real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_sub:real->real->real) (x:real)
             ((real_of_num:num->real)1))))
    ==> (?(n:num).
             (real_lt:real->real->bool) (y:real)
             ((real_pow:real->num->real) (x:real) (n:num))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "y:real")))),3,10;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
     ==> (!(y':real).
              ?(n:num).
                  (real_lt:real->real->bool) (y':real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_sub:real->real->real) (x:real)
                  ((real_of_num:num->real)1)))))
    ==> (?(n:num).
             (real_lt:real->real->bool) (y:real)
             ((real_pow:real->num->real) (x:real) (n:num))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT]),3,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x - &1") REAL_ARCH)),3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_ARCH_POW2 = Miz3_inline.prove
 (`!x. ?n. x < &2 pow n`,
  ("@binding:real.ml:1502:4:REAL_ARCH_POW2:0", {miz|!(x:real).
    ?(n:num).
        (real_lt:real->real->bool) (x:real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [1] by SIMP_TAC [REAL_ARCH_POW; REAL_OF_NUM_LT; ARITH];
|miz}));;

let REAL_ARCH_POW_INV = Miz3_inline.prove
 (`!x y. &0 < y /\ x < &1 ==> ?n. x pow n < y`,
  ("@binding:real.ml:1506:4:REAL_ARCH_POW_INV:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
    ==> (?(n:num).
             (real_lt:real->real->bool)
             ((real_pow:real->num->real) (x:real) (n:num))
             (y:real)) [1]
proof
  !(x:real) (y:real).
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (?(n:num).
               (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               (y:real)) [2]
  proof
    let x y be real;
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num).
             (real_lt:real->real->bool)
             ((real_pow:real->num->real) (x:real) (n:num))
             (y:real)) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [6];
      (real_lt:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)1))
      ((real_inv:real->real) (x:real)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_LT_INV2]),4,3,6;
      !(n:num).
          (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
          ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
          (n:num))
          ==> (real_lt:real->real->bool)
              ((real_pow:real->num->real) (x:real) (n:num))
              (y:real) [8]
      proof
        let n be num;
        assume (real_lt:real->real->bool)
               ((real_inv:real->real) (y:real))
               ((real_pow:real->num->real)
                ((real_inv:real->real) (x:real))
               (n:num)) [9];
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) (x:real) (n:num))))
        ((real_inv:real->real) ((real_inv:real->real) (y:real))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [GSYM REAL_POW_INV; REAL_LT_INV; REAL_LT_INV2]),4,3,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC BINOP_CONV [GSYM REAL_INV_INV]),4,3,6,9,10;
      (?(n:num).
           (real_lt:real->real->bool) ((real_inv:real->real) (y:real))
           ((real_pow:real->num->real) ((real_inv:real->real) (x:real))
           (n:num)))
      ==> (?(n:num).
               (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               (y:real)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,6,8;
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_inv:real->real) (x:real))
      ==> (?(n:num).
               (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               (y:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "inv(y)"))) (MATCH_MP REAL_ARCH_POW))),4,3,6,12;
      (real_lt:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)1))
      ((real_inv:real->real) (x:real))
      ==> (?(n:num).
               (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) (n:num))
               (y:real)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_INV_1]),4,3,6,13;
      ?(n:num).
          (real_lt:real->real->bool)
          ((real_pow:real->num->real) (x:real) (n:num))
          (y:real) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inv(&1) < inv(x)") MP_TAC),4,3,6,7,14;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,6,15;
    ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num).
             (real_lt:real->real->bool)
             ((real_pow:real->num->real) (x:real) (n:num))
             (y:real)) [16]
    proof
      assume ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real) [17];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_POW_1; REAL_LET_TRANS; REAL_NOT_LT]),4,3,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "&0 < x")),4,3,5,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The sign of a real number, as a real number.                              *)
(* ------------------------------------------------------------------------- *)

let real_sgn = new_definition
 `(real_sgn:real->real) x =
        if &0 < x then &1 else if x < &0 then -- &1 else &0`;;

let REAL_SGN_0 = Miz3_inline.prove
 (`real_sgn(&0) = &0`,
  ("@binding:real.ml:1525:4:REAL_SGN_0:0", {miz|(real_sgn:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1]
proof
  (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0)
   then (real_of_num:num->real)1
   else if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_num:num->real)0)
        then (real_neg:real->real) ((real_of_num:num->real)1)
        else (real_of_num:num->real)0) =
  (real_of_num:num->real)0 [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_NEG = Miz3_inline.prove
 (`!x. real_sgn(--x) = --(real_sgn x)`,
  ("@binding:real.ml:1529:4:REAL_SGN_NEG:0", {miz|!(x:real).
    (real_sgn:real->real) ((real_neg:real->real) (x:real)) =
    (real_neg:real->real) ((real_sgn:real->real) (x:real)) [1]
proof
  !(x:real).
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real))
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool)
               ((real_neg:real->real) (x:real))
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (real_neg:real->real)
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_ABS = Miz3_inline.prove
 (`!x. real_sgn(x) * abs(x) = x`,
  ("@binding:real.ml:1533:4:REAL_SGN_ABS:0", {miz|!(x:real).
    (real_mul:real->real->real) ((real_sgn:real->real) (x:real))
    ((real_abs:real->real) (x:real)) =
    (x:real) [1]
proof
  !(x:real).
      (real_mul:real->real->real)
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0)
      ((real_abs:real->real) (x:real)) =
      (x:real) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_ABS_ALT = Miz3_inline.prove
 (`!x. real_sgn x * x = abs x`,
  ("@binding:real.ml:1537:4:REAL_SGN_ABS_ALT:0", {miz|!(x:real).
    (real_mul:real->real->real) ((real_sgn:real->real) (x:real))
    (x:real) =
    (real_abs:real->real) (x:real) [1]
proof
  let x be real;
  (real_mul:real->real->real)
  (if (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (real_of_num:num->real)1
   else if (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0)
        then (real_neg:real->real) ((real_of_num:num->real)1)
        else (real_of_num:num->real)0)
  (x:real) =
  (real_abs:real->real) (x:real) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_EQ_SGN_ABS = Miz3_inline.prove
 (`!x y:real. x = y <=> real_sgn x = real_sgn y /\ abs x = abs y`,
  ("@binding:real.ml:1541:4:REAL_EQ_SGN_ABS:0", {miz|!(x:real) (y:real).
    ((x:real) = (y:real)) =
    ((real_sgn:real->real) (x:real) = (real_sgn:real->real) (y:real) /\
     (real_abs:real->real) (x:real) = (real_abs:real->real) (y:real)) [1] by MESON_TAC [REAL_SGN_ABS];
|miz}));;

let REAL_ABS_SGN = Miz3_inline.prove
 (`!x. abs(real_sgn x) = real_sgn(abs x)`,
  ("@binding:real.ml:1545:4:REAL_ABS_SGN:0", {miz|!(x:real).
    (real_abs:real->real) ((real_sgn:real->real) (x:real)) =
    (real_sgn:real->real) ((real_abs:real->real) (x:real)) [1]
proof
  !(x:real).
      (real_abs:real->real)
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real) (x:real))
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN = Miz3_inline.prove
 (`!x. real_sgn x = x / abs x`,
  ("@binding:real.ml:1549:4:REAL_SGN:0", {miz|!(x:real).
    (real_sgn:real->real) (x:real) =
    (real_div:real->real->real) (x:real)
    ((real_abs:real->real) (x:real)) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_sgn:real->real) (x:real) =
      (real_div:real->real->real) (x:real)
      ((real_abs:real->real) (x:real)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_SGN_0]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_sgn:real->real) (x:real) =
      (real_div:real->real->real) (x:real)
      ((real_abs:real->real) (x:real)) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    (real_sgn:real->real) (x:real) =
    (real_div:real->real->real)
    ((real_mul:real->real->real) ((real_sgn:real->real) (x:real))
    ((real_abs:real->real) (x:real)))
    ((real_abs:real->real) (x:real)) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [real_div; GSYM REAL_MUL_ASSOC; REAL_ABS_ZERO; REAL_MUL_RINV; REAL_MUL_RID]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [GSYM REAL_SGN_ABS]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
|miz}));;

let REAL_SGN_MUL = Miz3_inline.prove
 (`!x y. real_sgn(x * y) = real_sgn(x) * real_sgn(y)`,
  ("@binding:real.ml:1557:4:REAL_SGN_MUL:0", {miz|!(x:real) (y:real).
    (real_sgn:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((real_sgn:real->real) (x:real))
    ((real_sgn:real->real) (y:real)) [1]
proof
  !(x:real) (y:real).
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_abs:real->real) (x:real)))
      ((real_inv:real->real) ((real_abs:real->real) (y:real)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (x:real)
      ((real_inv:real->real) ((real_abs:real->real) (x:real))))
      ((real_mul:real->real->real) (y:real)
      ((real_inv:real->real) ((real_abs:real->real) (y:real)))) [2]
    by REAL_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SGN; REAL_ABS_MUL; real_div; REAL_INV_MUL]),2;
|miz}));;

let REAL_SGN_INV = Miz3_inline.prove
 (`!x. real_sgn(inv x) = real_sgn x`,
  ("@binding:real.ml:1562:4:REAL_SGN_INV:0", {miz|!(x:real).
    (real_sgn:real->real) ((real_inv:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) [1] by REWRITE_TAC
  [real_sgn;
  REAL_LT_INV_EQ;
  GSYM REAL_INV_NEG;
  REAL_ARITH (parse_term "x < &0 <=> &0 < --x")];
|miz}));;

let REAL_SGN_DIV = Miz3_inline.prove
 (`!x y. real_sgn(x / y) = real_sgn(x) / real_sgn(y)`,
  ("@binding:real.ml:1567:4:REAL_SGN_DIV:0", {miz|!(x:real) (y:real).
    (real_sgn:real->real)
    ((real_div:real->real->real) (x:real) (y:real)) =
    (real_div:real->real->real) ((real_sgn:real->real) (x:real))
    ((real_sgn:real->real) (y:real)) [1]
proof
  !(x:real) (y:real).
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (x:real)
      ((real_inv:real->real) (y:real)))
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_abs:real->real) (x:real)))
      ((real_abs:real->real) (y:real))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real) (x:real)
      ((real_inv:real->real) ((real_abs:real->real) (x:real))))
      ((real_mul:real->real->real) ((real_inv:real->real) (y:real))
      ((real_abs:real->real) (y:real))) [2] by REAL_ARITH_TAC;
  !(x:real) (y:real).
      (real_div:real->real->real)
      ((real_div:real->real->real) (x:real) (y:real))
      ((real_div:real->real->real) ((real_abs:real->real) (x:real))
      ((real_abs:real->real) (y:real))) =
      (real_div:real->real->real)
      ((real_div:real->real->real) (x:real)
      ((real_abs:real->real) (x:real)))
      ((real_div:real->real->real) (y:real)
      ((real_abs:real->real) (y:real))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SGN; REAL_ABS_DIV]),3;
|miz}));;

let REAL_SGN_EQ = Miz3_inline.prove
 (`(!x. real_sgn x = &0 <=> x = &0) /\
   (!x. real_sgn x = &1 <=> x > &0) /\
   (!x. real_sgn x = -- &1 <=> x < &0)`,
  ("@binding:real.ml:1573:4:REAL_SGN_EQ:0", {miz|(!(x:real).
     ((real_sgn:real->real) (x:real) = (real_of_num:num->real)0) =
     (x:real) =
     (real_of_num:num->real)0) /\
(!(x:real).
     ((real_sgn:real->real) (x:real) = (real_of_num:num->real)1) =
     (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
(!(x:real).
     ((real_sgn:real->real) (x:real) =
      (real_neg:real->real) ((real_of_num:num->real)1)) =
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)) [1]
proof
  (!(x:real).
       ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (real_of_num:num->real)0) =
       (x:real) =
       (real_of_num:num->real)0) /\
  (!(x:real).
       ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (real_of_num:num->real)1) =
       (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
  (!(x:real).
       ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (real_neg:real->real) ((real_of_num:num->real)1)) =
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)) [2]
    by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_CASES = Miz3_inline.prove
 (`!x. real_sgn x = &0 \/ real_sgn x = &1 \/ real_sgn x = -- &1`,
  ("@binding:real.ml:1579:4:REAL_SGN_CASES:0", {miz|!(x:real).
    (real_sgn:real->real) (x:real) = (real_of_num:num->real)0 \/
    (real_sgn:real->real) (x:real) = (real_of_num:num->real)1 \/
    (real_sgn:real->real) (x:real) =
    (real_neg:real->real) ((real_of_num:num->real)1) [1]
proof
  !(x:real).
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (real_of_num:num->real)0 \/
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (real_of_num:num->real)1 \/
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (real_neg:real->real) ((real_of_num:num->real)1) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_INEQS = Miz3_inline.prove
 (`(!x. &0 <= real_sgn x <=> &0 <= x) /\
   (!x. &0 < real_sgn x <=> &0 < x) /\
   (!x. &0 >= real_sgn x <=> &0 >= x) /\
   (!x. &0 > real_sgn x <=> &0 > x) /\
   (!x. &0 = real_sgn x <=> &0 = x) /\
   (!x. real_sgn x <= &0 <=> x <= &0) /\
   (!x. real_sgn x < &0 <=> x < &0) /\
   (!x. real_sgn x >= &0 <=> x >= &0) /\
   (!x. real_sgn x > &0 <=> x > &0) /\
   (!x. real_sgn x = &0 <=> x = &0)`,
  ("@binding:real.ml:1583:4:REAL_SGN_INEQS:0", {miz|(!(x:real).
     (real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_sgn:real->real) (x:real)) =
     (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
(!(x:real).
     (real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_sgn:real->real) (x:real)) =
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
(!(x:real).
     (real_ge:real->real->bool) ((real_of_num:num->real)0)
     ((real_sgn:real->real) (x:real)) =
     (real_ge:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
(!(x:real).
     (real_gt:real->real->bool) ((real_of_num:num->real)0)
     ((real_sgn:real->real) (x:real)) =
     (real_gt:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
(!(x:real).
     ((real_of_num:num->real)0 = (real_sgn:real->real) (x:real)) =
     (real_of_num:num->real)0 =
     (x:real)) /\
(!(x:real).
     (real_le:real->real->bool) ((real_sgn:real->real) (x:real))
     ((real_of_num:num->real)0) =
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
(!(x:real).
     (real_lt:real->real->bool) ((real_sgn:real->real) (x:real))
     ((real_of_num:num->real)0) =
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
(!(x:real).
     (real_ge:real->real->bool) ((real_sgn:real->real) (x:real))
     ((real_of_num:num->real)0) =
     (real_ge:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
(!(x:real).
     (real_gt:real->real->bool) ((real_sgn:real->real) (x:real))
     ((real_of_num:num->real)0) =
     (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
(!(x:real).
     ((real_sgn:real->real) (x:real) = (real_of_num:num->real)0) =
     (x:real) =
     (real_of_num:num->real)0) [1]
proof
  (!(x:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
  (!(x:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
  (!(x:real).
       (real_ge:real->real->bool) ((real_of_num:num->real)0)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (real_ge:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
  (!(x:real).
       (real_gt:real->real->bool) ((real_of_num:num->real)0)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (real_gt:real->real->bool) ((real_of_num:num->real)0) (x:real)) /\
  (!(x:real).
       ((real_of_num:num->real)0 =
        (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0)) =
       (real_of_num:num->real)0 =
       (x:real)) /\
  (!(x:real).
       (real_le:real->real->bool)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)
       ((real_of_num:num->real)0) =
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
  (!(x:real).
       (real_lt:real->real->bool)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)
       ((real_of_num:num->real)0) =
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
  (!(x:real).
       (real_ge:real->real->bool)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)
       ((real_of_num:num->real)0) =
       (real_ge:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
  (!(x:real).
       (real_gt:real->real->bool)
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)
       ((real_of_num:num->real)0) =
       (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)) /\
  (!(x:real).
       ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (real_of_num:num->real)0) =
       (x:real) =
       (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGN_POW = Miz3_inline.prove
 (`!x n. real_sgn(x pow n) = real_sgn(x) pow n`,
  ("@binding:real.ml:1596:4:REAL_SGN_POW:0", {miz|!(x:real) (n:num).
    (real_sgn:real->real) ((real_pow:real->num->real) (x:real) (n:num)) =
    (real_pow:real->num->real) ((real_sgn:real->real) (x:real)) (n:num) [1]
proof
  let x be real;
  (real_sgn:real->real) ((real_of_num:num->real)1) =
  (real_of_num:num->real)1 [2] by REWRITE_TAC [real_sgn; REAL_LT_01];
  (real_sgn:real->real) ((real_pow:real->num->real) (x:real) 0) =
  (real_pow:real->num->real) ((real_sgn:real->real) (x:real)) 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [REAL_SGN_MUL; real_pow]),2;
  !(n:num).
      (real_sgn:real->real)
      ((real_pow:real->num->real) (x:real) (n:num)) =
      (real_pow:real->num->real) ((real_sgn:real->real) (x:real))
      (n:num)
      ==> (real_sgn:real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) =
          (real_pow:real->num->real) ((real_sgn:real->real) (x:real))
          ((SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume (real_sgn:real->real)
           ((real_pow:real->num->real) (x:real) (n:num)) =
           (real_pow:real->num->real) ((real_sgn:real->real) (x:real))
           (n:num) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_SGN_MUL; real_pow]),5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let REAL_SGN_POW_2 = Miz3_inline.prove
 (`!x. real_sgn(x pow 2) = real_sgn(abs x)`,
  ("@binding:real.ml:1601:4:REAL_SGN_POW_2:0", {miz|!(x:real).
    (real_sgn:real->real) ((real_pow:real->num->real) (x:real) 2) =
    (real_sgn:real->real) ((real_abs:real->real) (x:real)) [1]
proof
  !(x:real).
      (if ~((real_pow:real->num->real) (x:real) 2 =
            (real_of_num:num->real)0)
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) =
      (if ~((real_abs:real->real) (x:real) = (real_of_num:num->real)0)
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) [2]
    by REWRITE_TAC [REAL_POW_EQ_0; REAL_ABS_ZERO; ARITH];
  !(x:real).
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) (x:real) 2)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool)
               ((real_pow:real->num->real) (x:real) 2)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real) (x:real))
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GSYM REAL_NOT_LE;
  REAL_ABS_POS;
  REAL_LE_POW_2;
  REAL_ARITH (parse_term "&0 <= x ==> (x <= &0 <=> x = &0)")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),3;
|miz}));;

let REAL_SGN_REAL_SGN = Miz3_inline.prove
 (`!x. real_sgn(real_sgn x) = real_sgn x`,
  ("@binding:real.ml:1608:4:REAL_SGN_REAL_SGN:0", {miz|!(x:real).
    (real_sgn:real->real) ((real_sgn:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) [1]
proof
  !(x:real).
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
           then (real_of_num:num->real)1
           else if (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0)
                then (real_neg:real->real) ((real_of_num:num->real)1)
                else (real_of_num:num->real)0)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool)
               (if (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (x:real)
                then (real_of_num:num->real)1
                else if (real_lt:real->real->bool) (x:real)
                        ((real_of_num:num->real)0)
                     then (real_neg:real->real)
                          ((real_of_num:num->real)1)
                     else (real_of_num:num->real)0)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) =
      (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (real_of_num:num->real)1
       else if (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0)
            then (real_neg:real->real) ((real_of_num:num->real)1)
            else (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_INV_SGN = Miz3_inline.prove
 (`!x. real_inv(real_sgn x) = real_sgn x`,
  ("@binding:real.ml:1612:4:REAL_INV_SGN:0", {miz|!(x:real).
    (real_inv:real->real) ((real_sgn:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) [1]
proof
  let x be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_inv:real->real) ((real_of_num:num->real)1) =
      (real_of_num:num->real)1 [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_INV_0; REAL_INV_1; REAL_INV_NEG]),3;
  (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_inv:real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1)) =
      (real_neg:real->real) ((real_of_num:num->real)1) [4]
  proof
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) [5];
    assume ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_INV_0; REAL_INV_1; REAL_INV_NEG]),6,5;
  ~(real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_inv:real->real) ((real_of_num:num->real)0) =
      (real_of_num:num->real)0 [7]
  proof
    assume ~(real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0) [8];
    assume ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_INV_0; REAL_INV_1; REAL_INV_NEG]),9,8;
  (real_inv:real->real)
  (if (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (real_of_num:num->real)1
   else if (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0)
        then (real_neg:real->real) ((real_of_num:num->real)1)
        else (real_of_num:num->real)0) =
  (if (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (real_of_num:num->real)1
   else if (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0)
        then (real_neg:real->real) ((real_of_num:num->real)1)
        else (real_of_num:num->real)0) [10]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT COND_CASES_TAC),2,4,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),10;
|miz}));;

let REAL_SGN_EQ_INEQ = Miz3_inline.prove
 (`!x y. real_sgn x = real_sgn y <=>
         x = y \/ abs(x - y) < max (abs x) (abs y)`,
  ("@binding:real.ml:1618:4:REAL_SGN_EQ_INEQ:0", {miz|!(x:real) (y:real).
    ((real_sgn:real->real) (x:real) = (real_sgn:real->real) (y:real)) =
    ((x:real) = (y:real) \/
     (real_lt:real->real->bool)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (x:real) (y:real)))
     ((real_max:real->real->real) ((real_abs:real->real) (x:real))
     ((real_abs:real->real) (y:real)))) [1]
proof
  !(x:real) (y:real).
      ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)) =
      ((x:real) = (y:real) \/
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (x:real) (y:real)))
       ((real_max:real->real->real) ((real_abs:real->real) (x:real))
       ((real_abs:real->real) (y:real)))) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGNS_EQ = Miz3_inline.prove
 (`!x y. real_sgn x = real_sgn y <=>
         (x = &0 <=> y = &0) /\
         (x > &0 <=> y > &0) /\
         (x < &0 <=> y < &0)`,
  ("@binding:real.ml:1623:4:REAL_SGNS_EQ:0", {miz|!(x:real) (y:real).
    ((real_sgn:real->real) (x:real) = (real_sgn:real->real) (y:real)) =
    (((x:real) = (real_of_num:num->real)0) =
     (y:real) =
     (real_of_num:num->real)0 /\
     (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0) =
     (real_gt:real->real->bool) (y:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) =
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  !(x:real) (y:real).
      ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)) =
      (((x:real) = (real_of_num:num->real)0) =
       (y:real) =
       (real_of_num:num->real)0 /\
       (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0) =
       (real_gt:real->real->bool) (y:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) =
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [2]
    by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

let REAL_SGNS_EQ_ALT = Miz3_inline.prove
 (`!x y. real_sgn x = real_sgn y <=>
         (x = &0 ==> y = &0) /\
         (x > &0 ==> y > &0) /\
         (x < &0 ==> y < &0)`,
  ("@binding:real.ml:1630:4:REAL_SGNS_EQ_ALT:0", {miz|!(x:real) (y:real).
    ((real_sgn:real->real) (x:real) = (real_sgn:real->real) (y:real)) =
    (((x:real) = (real_of_num:num->real)0
      ==> (y:real) = (real_of_num:num->real)0) /\
     ((real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (real_gt:real->real->bool) (y:real)
          ((real_of_num:num->real)0)) /\
     ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (y:real)
          ((real_of_num:num->real)0))) [1]
proof
  !(x:real) (y:real).
      ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0)) =
      (((x:real) = (real_of_num:num->real)0
        ==> (y:real) = (real_of_num:num->real)0) /\
       ((real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (real_gt:real->real->bool) (y:real)
            ((real_of_num:num->real)0)) /\
       ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) (y:real)
            ((real_of_num:num->real)0))) [2] by REAL_ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sgn]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful "without loss of generality" lemmas.                               *)
(* ------------------------------------------------------------------------- *)

let REAL_WLOG_LE = Miz3_inline.prove
 (`(!x y. P x y <=> P y x) /\ (!x y. x <= y ==> P x y) ==> !x y. P x y`,
  ("@binding:real.ml:1641:4:REAL_WLOG_LE:0", {miz|parameter P be real->real->bool;
(!(x:real) (y:real).
     (P:real->real->bool) (x:real) (y:real) =
     (P:real->real->bool) (y:real) (x:real)) /\
(!(x:real) (y:real).
     (real_le:real->real->bool) (x:real) (y:real)
     ==> (P:real->real->bool) (x:real) (y:real))
==> (!(x:real) (y:real). (P:real->real->bool) (x:real) (y:real)) [1] by MESON_TAC [REAL_LE_TOTAL];
|miz}));;

let REAL_WLOG_LT = Miz3_inline.prove
 (`(!x. P x x) /\ (!x y. P x y <=> P y x) /\ (!x y. x < y ==> P x y)
   ==> !x y. P x y`,
  ("@binding:real.ml:1645:4:REAL_WLOG_LT:0", {miz|parameter P be real->real->bool;
(!(x:real). (P:real->real->bool) (x:real) (x:real)) /\
(!(x:real) (y:real).
     (P:real->real->bool) (x:real) (y:real) =
     (P:real->real->bool) (y:real) (x:real)) /\
(!(x:real) (y:real).
     (real_lt:real->real->bool) (x:real) (y:real)
     ==> (P:real->real->bool) (x:real) (y:real))
==> (!(x:real) (y:real). (P:real->real->bool) (x:real) (y:real)) [1] by MESON_TAC [REAL_LT_TOTAL];
|miz}));;

let REAL_WLOG_LE_3 = Miz3_inline.prove
 (`!P. (!x y z. P x y z ==> P y x z /\ P x z y) /\
       (!x y z:real. x <= y /\ y <= z ==> P x y z)
       ==> !x y z. P x y z`,
  ("@binding:real.ml:1650:4:REAL_WLOG_LE_3:0", {miz|!(P:real->real->real->bool).
    (!(x:real) (y:real) (z:real).
         (P:real->real->real->bool) (x:real) (y:real) (z:real)
         ==> (P:real->real->real->bool) (y:real) (x:real) (z:real) /\
             (P:real->real->real->bool) (x:real) (z:real) (y:real)) /\
    (!(x:real) (y:real) (z:real).
         (real_le:real->real->bool) (x:real) (y:real) /\
         (real_le:real->real->bool) (y:real) (z:real)
         ==> (P:real->real->real->bool) (x:real) (y:real) (z:real))
    ==> (!(x:real) (y:real) (z:real).
             (P:real->real->real->bool) (x:real) (y:real) (z:real)) [1] by MESON_TAC [REAL_LE_TOTAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Square roots. The existence derivation is laborious but independent of    *)
(* any analytic or topological machinery, just using completeness directly.  *)
(* We totalize by making sqrt(-x) = -sqrt(x), which looks rather unnatural   *)
(* but allows many convenient properties to be used without sideconditions.  *)
(* ------------------------------------------------------------------------- *)

let sqrt = new_definition
 `sqrt(x) = @y. real_sgn y = real_sgn x /\ y pow 2 = abs x`;;

let SQRT_UNIQUE = Miz3_inline.prove
 (`!x y. &0 <= y /\ y pow 2 = x ==> sqrt(x) = y`,
  ("@binding:real.ml:1666:4:SQRT_UNIQUE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_pow:real->num->real) (y:real) 2 = (x:real)
    ==> (sqrt:real->real) (x:real) = (y:real) [1]
proof
  !(x:real) (y:real).
      (real_pow:real->num->real) (y:real) 2 = (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (sqrt:real->real) (x:real) = (y:real) [2]
  proof
    let x y be real;
    assume (real_pow:real->num->real) (y:real) 2 = (x:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [4];
    !(z:real).
        ((real_sgn:real->real) (z:real) =
         (real_sgn:real->real) ((real_abs:real->real) (y:real)) /\
         (real_pow:real->num->real) (z:real) 2 =
         (real_pow:real->num->real) ((real_abs:real->real) (y:real)) 2) =
        (z:real) =
        (y:real) [5]
    proof
      let z be real;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (z:real)
            then (real_of_num:num->real)1
            else if (real_lt:real->real->bool) (z:real)
                    ((real_of_num:num->real)0)
                 then (real_neg:real->real) ((real_of_num:num->real)1)
                 else (real_of_num:num->real)0) =
           (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (y:real)
            then (real_of_num:num->real)1
            else if (real_lt:real->real->bool) (y:real)
                    ((real_of_num:num->real)0)
                 then (real_neg:real->real) ((real_of_num:num->real)1)
                 else (real_of_num:num->real)0) /\
           ((z:real) = (y:real) \/
            (z:real) = (real_neg:real->real) (y:real))) =
          (z:real) =
          (y:real) [6] by REAL_ARITH_TAC;
      ((if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (z:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (z:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) =
       (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real)
        then (real_of_num:num->real)1
        else if (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0)
             then (real_neg:real->real) ((real_of_num:num->real)1)
             else (real_of_num:num->real)0) /\
       ((z:real) = (y:real) \/
        (z:real) = (real_neg:real->real) (y:real))) =
      (z:real) =
      (y:real) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,6;
      ((real_sgn:real->real) (z:real) = (real_sgn:real->real) (y:real) /\
       ((z:real) = (y:real) \/
        (z:real) = (real_neg:real->real) (y:real))) =
      (z:real) =
      (y:real) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_sgn]),4,7;
      ((real_sgn:real->real) (z:real) = (real_sgn:real->real) (y:real) /\
       (real_pow:real->num->real) (z:real) 2 =
       (real_pow:real->num->real) (y:real) 2) =
      (z:real) =
      (y:real) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_ENTIRE;
  REAL_SUB_0;
  REAL_ARITH (parse_term "x pow 2 = y pow 2 <=> (x - y) * (x - --y) = &0")]),4,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_abs]),4,9;
    !(y':real).
        ((real_sgn:real->real) (y':real) =
         (real_sgn:real->real) ((real_abs:real->real) (y:real)) /\
         (real_pow:real->num->real) (y':real) 2 =
         (real_pow:real->num->real) ((real_abs:real->real) (y:real)) 2) =
        (y':real) =
        (y:real) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "z:real")),4,5;
    !(y':real).
        (\(y'':real).
             (real_sgn:real->real) (y'':real) =
             (real_sgn:real->real)
             ((real_pow:real->num->real) (y:real) 2) /\
             (real_pow:real->num->real) (y'':real) 2 =
             (real_abs:real->real)
             ((real_pow:real->num->real) (y:real) 2))
        (y':real) =
        (y':real) =
        (y:real) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_SGN_POW_2; REAL_ABS_POW]),4,10;
    !(y':real).
        (\(y'':real).
             (real_sgn:real->real) (y'':real) =
             (real_sgn:real->real) (x:real) /\
             (real_pow:real->num->real) (y'':real) 2 =
             (real_abs:real->real) (x:real))
        (y':real) =
        (y':real) =
        (y:real) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),4,3,11;
    (@(y':real).
         (real_sgn:real->real) (y':real) =
         (real_sgn:real->real) (x:real) /\
         (real_pow:real->num->real) (y':real) 2 =
         (real_abs:real->real) (x:real)) =
    (y:real) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),4,3,12;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [sqrt]),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POW_2_SQRT = Miz3_inline.prove
 (`!x. &0 <= x ==> sqrt(x pow 2) = x`,
  ("@binding:real.ml:1677:4:POW_2_SQRT:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (sqrt:real->real) ((real_pow:real->num->real) (x:real) 2) =
        (x:real) [1] by MESON_TAC [SQRT_UNIQUE];
|miz}));;

let SQRT_0 = Miz3_inline.prove
 (`sqrt(&0) = &0`,
  ("@binding:real.ml:1681:4:SQRT_0:0", {miz|(sqrt:real->real) ((real_of_num:num->real)0) = (real_of_num:num->real)0 [1] by MESON_TAC [SQRT_UNIQUE; REAL_POW_2; REAL_MUL_LZERO; REAL_POS];
|miz}));;

let SQRT_1 = Miz3_inline.prove
 (`sqrt(&1) = &1`,
   ("@binding:real.ml:1685:4:SQRT_1:0", {miz|(sqrt:real->real) ((real_of_num:num->real)1) = (real_of_num:num->real)1 [1] by MESON_TAC [SQRT_UNIQUE; REAL_POW_2; REAL_MUL_LID; REAL_POS];
|miz}));;

let POW_2_SQRT_ABS = Miz3_inline.prove
 (`!x. sqrt(x pow 2) = abs(x)`,
  ("@binding:real.ml:1689:4:POW_2_SQRT_ABS:0", {miz|!(x:real).
    (sqrt:real->real) ((real_pow:real->num->real) (x:real) 2) =
    (real_abs:real->real) (x:real) [1]
proof
  let x be real;
  (real_abs:real->real) ((real_mul:real->real->real) (x:real) (x:real)) =
  (real_mul:real->real->real) (x:real) (x:real) [2]
    by REWRITE_TAC [real_abs; REAL_LE_SQUARE];
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_abs:real->real) (x:real)) /\
  (real_pow:real->num->real) ((real_abs:real->real) (x:real)) 2 =
  (real_pow:real->num->real) (x:real) 2 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_POS; REAL_POW_2; GSYM REAL_ABS_MUL]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_UNIQUE),3;
|miz}));;

let SQRT_WORKS_GEN = Miz3_inline.prove
 (`!x. real_sgn(sqrt x) = real_sgn x /\ sqrt(x) pow 2 = abs x`,
  ("@binding:real.ml:1695:4:SQRT_WORKS_GEN:0", {miz|!(x:real).
    (real_sgn:real->real) ((sqrt:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) /\
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real) [1]
proof
  let x be real;
  !(x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (?(y:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (y:real) /\
               (real_pow:real->num->real) (y:real) 2 = (x:real)) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    !(y:real).
        (real_pow:real->num->real) (y:real) 2 = (x:real)
        ==> (?(y':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (y':real) /\
                 (real_pow:real->num->real) (y':real) 2 = (x:real)) [4]
    proof
      let y be real;
      assume (real_pow:real->num->real) (y:real) 2 = (x:real) [5];
      (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
      (x:real)
      ==> (F:bool) [6]
      proof
        assume (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
               (x:real) [7];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
            (x:real)
        ==> (F:bool) [8] by REAL_ARITH_TAC;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,7,8;
      ~((y:real) = (real_of_num:num->real)0) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),3,5,6;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_abs:real->real) (y:real)) /\
      (real_pow:real->num->real) ((real_abs:real->real) (y:real)) 2 =
      (x:real) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_POW2_ABS; GSYM REAL_ABS_NZ]),3,5,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs y:real")),3,5,10;
    !(x':real).
        (real_pow:real->num->real) (x':real) 2 = (x:real)
        ==> (?(y:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (y:real) /\
                 (real_pow:real->num->real) (y:real) 2 = (x:real)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:real")),3,4;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     ==> (?(x':real).
              (real_pow:real->num->real) (x':real) 2 = (x:real)))
    ==> (?(y:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) /\
             (real_pow:real->num->real) (y:real) 2 = (x:real)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"!x y. x pow 2 < y ==> ?x'. x < x' /\\\\ x' pow 2 < y\"),\n      (thenl_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (EXISTS_TAC\n                                 (parse_term\n                                    \"abs x + min (&1) ((y - x pow 2) / (&2 * abs x + &2))\")))\n                           (ASSUME_TAC\n                              (REAL_ARITH\n                                 (parse_term\n                                    \"&0 < &2 * abs x + &1 /\\\\ &0 < &2 * abs x + &2\"))))\n                        (ASM_SIMP_TAC\n                           [REAL_LT_DIV;\n                           REAL_SUB_LT;\n                           REAL_ARITH\n                             (parse_term \"&0 < y ==> x < abs x + min (&1) y\")]))\n                     (REWRITE_TAC\n                        [REAL_ARITH\n                           (parse_term\n                              \"(x + e) pow 2 = e * (&2 * x + e) + x pow 2\")]))\n                  (REWRITE_TAC [REAL_POW2_ABS; GSYM REAL_LT_SUB_LADD]))\n               (TRANS_TAC REAL_LET_TRANS\n                  (parse_term\n                     \"(y - x pow 2) / (&2 * abs x + &2) * (&2 * abs x + &1)\")))\n            CONJ_TAC)\n         [then_\n            (then_\n               (then_ (MATCH_MP_TAC REAL_LE_MUL2)\n                  (REWRITE_TAC\n                     [REAL_LE_MIN; REAL_POS; REAL_MIN_LE; REAL_LE_REFL]))\n               (ASM_SIMP_TAC\n                  [REAL_LE_ADD;\n                  REAL_POS;\n                  REAL_LE_MUL;\n                  REAL_ABS_POS;\n                  REAL_LT_IMP_LE;\n                  REAL_LT_DIV;\n                  REAL_SUB_LT;\n                  REAL_LE_MIN]))\n            (REWRITE_TAC [REAL_LE_LADD; REAL_MIN_LE; REAL_LE_REFL]);\n         then_\n           (then_\n              (then_\n                 (SIMP_TAC\n                    [real_div;\n                    REAL_ARITH\n                      (parse_term \"(a * inv b) * c = (a * c) * inv b\")])\n                 (REWRITE_TAC [GSYM real_div]))\n              (ASM_SIMP_TAC [REAL_LT_LDIV_EQ; REAL_LT_LMUL_EQ; REAL_SUB_LT]))\n           REAL_ARITH_TAC])) in\nlet lemma' =\n  prove\n    ((parse_term\n        \"!x y. &0 < x /\\\\ &0 < y /\\\\ y < x pow 2\\n           ==> ?x'. x' < x /\\\\ &0 < x' /\\\\ y < x' pow 2\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (thenl_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (then_ (REPEAT STRIP_TAC)\n                                                (MP_TAC\n                                                   (ISPECL\n                                                      [parse_term\n                                                         \"inv(abs x):real\";\n                                                      parse_term \"inv y:real\"]\n                                                      lemma)))\n                                             (ASM_SIMP_TAC\n                                                [REAL_POW_INV;\n                                                REAL_POW2_ABS;\n                                                REAL_LT_INV2]))\n                                          (REWRITE_TAC [GSYM REAL_ABS_INV]))\n                                       (DISCH_THEN\n                                          (X_CHOOSE_THEN\n                                             (parse_term \"x':real\")\n                                             STRIP_ASSUME_TAC)))\n                                    (EXISTS_TAC (parse_term \"inv x':real\")))\n                                 (REWRITE_TAC [REAL_POW_INV]))\n                              (REWRITE_TAC [REAL_LT_INV_EQ])) CONJ_TAC)\n                        [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV];\n                        then_\n                          (thenl_ CONJ_TAC\n                             [then_ (REPEAT (POP_ASSUM MP_TAC))\n                                REAL_ARITH_TAC;\n                             ALL_TAC])\n                          (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV])])\n                     (MATCH_MP_TAC REAL_LT_INV2))\n                  (thenl_ CONJ_TAC\n                     [ALL_TAC;\n                     then_ (REPEAT (POP_ASSUM MP_TAC)) REAL_ARITH_TAC]))\n               (ASM_REWRITE_TAC [REAL_LT_INV_EQ; REAL_LT_POW_2]))\n            (REPEAT (POP_ASSUM MP_TAC))) REAL_ARITH_TAC)) in\nlet main_lemma =\n  prove\n    ((parse_term \"!y. &0 < y ==> ?x. x pow 2 = y\"),\n      (thenl_\n         (then_\n            (then_\n               (thenl_\n                  (then_\n                     (then_\n                        (then_\n                           (then_ (REPEAT STRIP_TAC)\n                              (FIRST_ASSUM\n                                 ((o) ASSUME_TAC (MATCH_MP REAL_LT_IMP_NZ))))\n                           (MP_TAC\n                              (ISPEC\n                                 (parse_term \"\\\\x. &0 <= x /\\\\ x pow 2 <= y\")\n                                 REAL_COMPLETE))) (REWRITE_TAC [])) ANTS_TAC)\n                  [then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (then_\n                                                (thenl_ CONJ_TAC\n                                                   [then_\n                                                      (then_\n                                                         (EXISTS_TAC\n                                                            (parse_term \"&0\"))\n                                                         (REPEAT\n                                                            (POP_ASSUM MP_TAC)))\n                                                      REAL_ARITH_TAC;\n                                                   ALL_TAC])\n                                                (EXISTS_TAC\n                                                   (parse_term \"y + &1\")))\n                                             (X_GEN_TAC (parse_term \"x:real\")))\n                                          (DISCH_THEN\n                                             (CONJUNCTS_THEN2 ASSUME_TAC\n                                                MP_TAC)))\n                                       (GEN_REWRITE_TAC I\n                                          [GSYM CONTRAPOS_THM]))\n                                    (REWRITE_TAC [REAL_NOT_LE])) DISCH_TAC)\n                              (TRANS_TAC REAL_LET_TRANS\n                                 (parse_term \"(y + &1) pow 2\")))\n                           (ASM_SIMP_TAC\n                              [GSYM REAL_LT_SQUARE_ABS;\n                              REAL_POW_LT;\n                              REAL_ARITH\n                                (parse_term\n                                   \"&0 < y /\\\\ &0 < y pow 2 ==> y <= (y + &1) pow 2\")]))\n                        (REPEAT (POP_ASSUM MP_TAC))) REAL_ARITH_TAC;\n                  then_\n                    (then_ (MATCH_MP_TAC MONO_EXISTS)\n                       (X_GEN_TAC (parse_term \"s:real\"))) STRIP_TAC])\n               (REWRITE_TAC [GSYM REAL_LE_ANTISYM; GSYM REAL_NOT_LT]))\n            (REPEAT STRIP_TAC))\n         [thenl_\n            (then_\n               (then_\n                  (MP_TAC\n                     (ISPECL [parse_term \"s:real\"; parse_term \"y:real\"]\n                        lemma')) (ASM_REWRITE_TAC [NOT_IMP])) CONJ_TAC)\n            [then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (UNDISCH_TAC\n                                          (parse_term \"y:real < s pow 2\"))\n                                       (ASM_CASES_TAC (parse_term \"s = &0\")))\n                                    (ASM_REWRITE_TAC [REAL_LT_LE]))\n                                 (REWRITE_TAC [REAL_POW_ZERO]))\n                              (CONV_TAC NUM_REDUCE_CONV))\n                           (ASM_REWRITE_TAC [REAL_NOT_LE])) STRIP_TAC)\n                     (FIRST_X_ASSUM MATCH_MP_TAC))\n                  (UNDISCH_TAC (parse_term \"&0 < y\"))) REAL_ARITH_TAC;\n            then_\n              (then_\n                 (then_\n                    (then_\n                       (then_\n                          (then_\n                             (then_\n                                (then_\n                                   (then_\n                                      (then_\n                                         (then_\n                                            (DISCH_THEN\n                                               (X_CHOOSE_THEN\n                                                  (parse_term \"z:real\")\n                                                  (CONJUNCTS_THEN2 MP_TAC\n                                                     STRIP_ASSUME_TAC)))\n                                            (REWRITE_TAC [REAL_NOT_LT]))\n                                         (FIRST_X_ASSUM MATCH_MP_TAC))\n                                      (X_GEN_TAC (parse_term \"x:real\")))\n                                   (DISCH_THEN\n                                      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))\n                                (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]))\n                             (REWRITE_TAC [REAL_NOT_LE])) DISCH_TAC)\n                       (TRANS_TAC REAL_LTE_TRANS\n                          (parse_term \"(z:real) pow 2\")))\n                    (ASM_REWRITE_TAC [GSYM REAL_LE_SQUARE_ABS]))\n                 (REPEAT (POP_ASSUM MP_TAC))) REAL_ARITH_TAC];\n         then_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (MP_TAC\n                          (ISPECL [parse_term \"s:real\"; parse_term \"y:real\"]\n                             lemma)) (ASM_REWRITE_TAC []))\n                    (DISCH_THEN\n                       (X_CHOOSE_THEN (parse_term \"z:real\")\n                          (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))\n                 (MATCH_MP_TAC\n                    (REAL_ARITH (parse_term \"abs z <= s ==> s < z ==> F\"))))\n              (FIRST_X_ASSUM MATCH_MP_TAC))\n           (ASM_SIMP_TAC [REAL_ABS_POS; REAL_POW2_ABS; REAL_LT_IMP_LE])])) in\nMP_TAC (SPEC (parse_term \"x:real\") main_lemma)"),3,13;
  (!(x':real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x':real)
       ==> (?(y:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (y:real) /\
                (real_pow:real->num->real) (y:real) 2 = (x':real)))
  ==> (?(y:real).
           (real_sgn:real->real) (y:real) =
           (real_sgn:real->real) (x:real) /\
           (real_pow:real->num->real) (y:real) 2 =
           (real_abs:real->real) (x:real)) [14]
  proof
    assume !(x:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real)
               ==> (?(y:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (y:real) /\
                        (real_pow:real->num->real) (y:real) 2 =
                        (x:real)) [15];
    (x:real) = (real_of_num:num->real)0
    ==> (?(y:real).
             (real_sgn:real->real) (y:real) =
             (real_sgn:real->real) (x:real) /\
             (real_pow:real->num->real) (y:real) 2 =
             (real_abs:real->real) (x:real)) [16]
    proof
      assume (x:real) = (real_of_num:num->real)0 [17];
      (real_pow:real->num->real) ((real_of_num:num->real)0) 2 =
      (real_abs:real->real) ((real_of_num:num->real)0) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ZERO; ARITH]),15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_SGN_0; REAL_SGN_EQ; UNWIND_THM2]),15,17,18;
    ~((x:real) = (real_of_num:num->real)0)
    ==> (?(y:real).
             (real_sgn:real->real) (y:real) =
             (real_sgn:real->real) (x:real) /\
             (real_pow:real->num->real) (y:real) 2 =
             (real_abs:real->real) (x:real)) [19]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [20];
      !(y:real).
          (real_pow:real->num->real) (y:real) 2 =
          (real_abs:real->real) (x:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (y:real)
          ==> (?(y':real).
                   (real_sgn:real->real) (y':real) =
                   (real_sgn:real->real) (x:real) /\
                   (real_pow:real->num->real) (y':real) 2 =
                   (real_abs:real->real) (x:real)) [21]
      proof
        let y be real;
        assume (real_pow:real->num->real) (y:real) 2 =
               (real_abs:real->real) (x:real) [22];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (y:real) [23];
        (real_mul:real->real->real)
        (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0)
        ((real_of_num:num->real)1) =
        (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) /\
        (real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)) =
        (real_abs:real->real) (x:real) [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_MUL_LID; REAL_MUL_RID]),20,23,22;
        (real_mul:real->real->real) ((real_sgn:real->real) (x:real))
        ((real_sgn:real->real) (y:real)) =
        (real_sgn:real->real) (x:real) /\
        (real_mul:real->real->real)
        ((real_sgn:real->real) ((real_abs:real->real) (x:real)))
        ((real_abs:real->real) (x:real)) =
        (real_abs:real->real) (x:real) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [real_sgn; REAL_ARITH (parse_term "&0 < abs x <=> ~(x = &0)")]),20,23,22,24;
        (real_sgn:real->real)
        ((real_mul:real->real->real) ((real_sgn:real->real) (x:real))
        (y:real)) =
        (real_sgn:real->real) (x:real) /\
        (real_mul:real->real->real)
        ((real_sgn:real->real) ((real_abs:real->real) (x:real)))
        ((real_abs:real->real) (x:real)) =
        (real_abs:real->real) (x:real) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_SGN_MUL; REAL_SGN_REAL_SGN]),20,23,22,25;
        (real_sgn:real->real)
        ((real_mul:real->real->real) ((real_sgn:real->real) (x:real))
        (y:real)) =
        (real_sgn:real->real) (x:real) /\
        (real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_sgn:real->real) (x:real))
        (y:real))
        2 =
        (real_abs:real->real) (x:real) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_POW_MUL; GSYM REAL_SGN_POW; REAL_SGN_POW_2]),20,23,22,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "real_sgn x * y")),20,23,22,27;
      (?(y:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) /\
           (real_pow:real->num->real) (y:real) 2 =
           (real_abs:real->real) (x:real))
      ==> (?(y:real).
               (real_sgn:real->real) (y:real) =
               (real_sgn:real->real) (x:real) /\
               (real_pow:real->num->real) (y:real) 2 =
               (real_abs:real->real) (x:real)) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:real") STRIP_ASSUME_TAC)),20,21;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_abs:real->real) (x:real))
       ==> (?(y:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (y:real) /\
                (real_pow:real->num->real) (y:real) 2 =
                (real_abs:real->real) (x:real)))
      ==> (?(y:real).
               (real_sgn:real->real) (y:real) =
               (real_sgn:real->real) (x:real) /\
               (real_pow:real->num->real) (y:real) 2 =
               (real_abs:real->real) (x:real)) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ]),20,28;
      ?(y:real).
          (real_sgn:real->real) (y:real) =
          (real_sgn:real->real) (x:real) /\
          (real_pow:real->num->real) (y:real) 2 =
          (real_abs:real->real) (x:real) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "abs x")))),15,20,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_SGN_0; REAL_SGN_EQ; UNWIND_THM2]),15,20,30;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "x = &0")),15,16,19;
  ?(y:real).
      (real_sgn:real->real) (y:real) = (real_sgn:real->real) (x:real) /\
      (real_pow:real->num->real) (y:real) 2 =
      (real_abs:real->real) (x:real) [31] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!x. &0 < x ==> ?y. &0 < y /\\ y pow 2 = x")
  ASSUME_TAC),2,14;
  (real_sgn:real->real)
  (@(y:real).
       (real_sgn:real->real) (y:real) = (real_sgn:real->real) (x:real) /\
       (real_pow:real->num->real) (y:real) 2 =
       (real_abs:real->real) (x:real)) =
  (real_sgn:real->real) (x:real) /\
  (real_pow:real->num->real)
  (@(y:real).
       (real_sgn:real->real) (y:real) = (real_sgn:real->real) (x:real) /\
       (real_pow:real->num->real) (y:real) 2 =
       (real_abs:real->real) (x:real))
  2 =
  (real_abs:real->real) (x:real) [32]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),31;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sqrt]),32;
|miz}));;

let SQRT_UNIQUE_GEN = Miz3_inline.prove
 (`!x y. real_sgn y = real_sgn x /\ y pow 2 = abs x ==> sqrt x = y`,
  ("@binding:real.ml:1800:4:SQRT_UNIQUE_GEN:0", {miz|!(x:real) (y:real).
    (real_sgn:real->real) (y:real) = (real_sgn:real->real) (x:real) /\
    (real_pow:real->num->real) (y:real) 2 =
    (real_abs:real->real) (x:real)
    ==> (sqrt:real->real) (x:real) = (y:real) [1]
proof
  let x y be real;
  (y:real) = (sqrt:real->real) (x:real)
  ==> (real_sgn:real->real) (y:real) =
      (real_sgn:real->real) ((sqrt:real->real) (x:real))
  ==> (sqrt:real->real) (x:real) = (y:real) [2]
  proof
    assume (y:real) = (sqrt:real->real) (x:real) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_SGN_NEG]),3;
  (y:real) = (real_neg:real->real) ((sqrt:real->real) (x:real))
  ==> (real_sgn:real->real) (y:real) =
      (real_sgn:real->real) ((sqrt:real->real) (x:real))
  ==> (sqrt:real->real) (x:real) = (y:real) [4]
  proof
    assume (y:real) =
           (real_neg:real->real) ((sqrt:real->real) (x:real)) [5];
    (real_neg:real->real)
    ((real_sgn:real->real) ((sqrt:real->real) (x:real))) =
    (real_sgn:real->real) ((sqrt:real->real) (x:real))
    ==> (sqrt:real->real) (x:real) =
        (real_neg:real->real) ((sqrt:real->real) (x:real)) [6] by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [REAL_ARITH (parse_term "--x = x <=> x = &0");
  REAL_SGN_EQ;
  REAL_NEG_0;
  SQRT_0]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_SGN_NEG]),5,6;
  (y:real) = (sqrt:real->real) (x:real) \/
  (y:real) = (real_neg:real->real) ((sqrt:real->real) (x:real))
  ==> (real_sgn:real->real) (y:real) =
      (real_sgn:real->real) ((sqrt:real->real) (x:real))
  ==> (sqrt:real->real) (x:real) = (y:real) [7]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,4;
  (real_sgn:real->real) (y:real) =
  (real_sgn:real->real) ((sqrt:real->real) (x:real)) /\
  ((y:real) = (sqrt:real->real) (x:real) \/
   (y:real) = (real_neg:real->real) ((sqrt:real->real) (x:real)))
  ==> (sqrt:real->real) (x:real) = (y:real) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ_ALT]),7;
  (real_sgn:real->real) (x:real) =
  (real_sgn:real->real) ((sqrt:real->real) (x:real)) /\
  (real_abs:real->real) (x:real) =
  (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2
  ==> (real_sgn:real->real) (y:real) =
      (real_sgn:real->real) ((sqrt:real->real) (x:real)) /\
      ((y:real) = (sqrt:real->real) (x:real) \/
       (y:real) = (real_neg:real->real) ((sqrt:real->real) (x:real)))
  ==> (sqrt:real->real) (x:real) = (y:real) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),8;
  (real_sgn:real->real) (x:real) =
  (real_sgn:real->real) ((sqrt:real->real) (x:real)) /\
  (real_abs:real->real) (x:real) =
  (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2
  ==> (real_sgn:real->real) (y:real) = (real_sgn:real->real) (x:real) /\
      (real_pow:real->num->real) (y:real) 2 =
      (real_abs:real->real) (x:real)
  ==> (sqrt:real->real) (x:real) = (y:real) [10]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_ENTIRE;
  REAL_SUB_0;
  REAL_ARITH
    (parse_term "x pow 2 = y pow 2 <=> (x:real - y) * (x - --y) = &0")]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (GSYM (SPEC (parse_term "x:real") SQRT_WORKS_GEN))),10;
|miz}));;

let SQRT_NEG = Miz3_inline.prove
 (`!x. sqrt(--x) = --sqrt(x)`,
  ("@binding:real.ml:1810:4:SQRT_NEG:0", {miz|!(x:real).
    (sqrt:real->real) ((real_neg:real->real) (x:real)) =
    (real_neg:real->real) ((sqrt:real->real) (x:real)) [1]
proof
  let x be real;
  (real_neg:real->real)
  ((real_sgn:real->real) ((sqrt:real->real) (x:real))) =
  (real_neg:real->real) ((real_sgn:real->real) (x:real)) /\
  (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
  (real_abs:real->real) (x:real) [2] by REWRITE_TAC [SQRT_WORKS_GEN];
  (real_sgn:real->real)
  ((real_neg:real->real) ((sqrt:real->real) (x:real))) =
  (real_sgn:real->real) ((real_neg:real->real) (x:real)) /\
  (real_pow:real->num->real)
  ((real_neg:real->real) ((sqrt:real->real) (x:real)))
  2 =
  (real_abs:real->real) ((real_neg:real->real) (x:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_SGN_NEG; REAL_POW_NEG; REAL_ABS_NEG; ARITH]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_UNIQUE_GEN),3;
|miz}));;

let REAL_SGN_SQRT = Miz3_inline.prove
 (`!x. real_sgn(sqrt x) = real_sgn x`,
  ("@binding:real.ml:1816:4:REAL_SGN_SQRT:0", {miz|!(x:real).
    (real_sgn:real->real) ((sqrt:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) [1] by REWRITE_TAC [SQRT_WORKS_GEN];
|miz}));;

let SQRT_WORKS = Miz3_inline.prove
 (`!x. &0 <= x ==> &0 <= sqrt(x) /\ sqrt(x) pow 2 = x`,
  ("@binding:real.ml:1820:4:SQRT_WORKS:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) /\
        (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (x:real) [1]
proof
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((sqrt:real->real) (x:real)) [2]
  proof
    let x be real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((sqrt:real->real) (x:real))
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool)
                 ((sqrt:real->real) (x:real))
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) /\
        (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (real_abs:real->real) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [4] by REAL_ARITH_TAC;
    (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real))
     then (real_of_num:num->real)1
     else if (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
             ((real_of_num:num->real)0)
          then (real_neg:real->real) ((real_of_num:num->real)1)
          else (real_of_num:num->real)0) =
    (if (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     then (real_of_num:num->real)1
     else if (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0)
          then (real_neg:real->real) ((real_of_num:num->real)1)
          else (real_of_num:num->real)0) /\
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,4;
    (real_sgn:real->real) ((sqrt:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) /\
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_sgn]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") SQRT_WORKS_GEN)),3,6;
  !(x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
          (x:real) [7]
  proof
    let x be real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [8];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((sqrt:real->real) (x:real))
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool)
                 ((sqrt:real->real) (x:real))
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) =
        (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
         then (real_of_num:num->real)1
         else if (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0)
              then (real_neg:real->real) ((real_of_num:num->real)1)
              else (real_of_num:num->real)0) /\
        (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (real_abs:real->real) (x:real)
    ==> (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (x:real) [9] by REAL_ARITH_TAC;
    (if (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real))
     then (real_of_num:num->real)1
     else if (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
             ((real_of_num:num->real)0)
          then (real_neg:real->real) ((real_of_num:num->real)1)
          else (real_of_num:num->real)0) =
    (if (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
     then (real_of_num:num->real)1
     else if (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0)
          then (real_neg:real->real) ((real_of_num:num->real)1)
          else (real_of_num:num->real)0) /\
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real)
    ==> (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (x:real) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (POP_ASSUM MP_TAC)),8,9;
    (real_sgn:real->real) ((sqrt:real->real) (x:real)) =
    (real_sgn:real->real) (x:real) /\
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real)
    ==> (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (x:real) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_sgn]),8,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") SQRT_WORKS_GEN)),8,11;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz}));;

let REAL_POS_EQ_SQUARE = Miz3_inline.prove
 (`!x. &0 <= x <=> ?y. y pow 2 = x`,
  ("@binding:real.ml:1825:4:REAL_POS_EQ_SQUARE:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) =
    (?(y:real). (real_pow:real->num->real) (y:real) 2 = (x:real)) [1] by MESON_TAC [REAL_LE_POW_2; SQRT_WORKS];
|miz}));;

let SQRT_POS_LE = Miz3_inline.prove
 (`!x. &0 <= x ==> &0 <= sqrt(x)`,
  ("@binding:real.ml:1829:4:SQRT_POS_LE:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [1] by MESON_TAC [SQRT_WORKS];
|miz}));;

let SQRT_POW_2 = Miz3_inline.prove
 (`!x. &0 <= x ==> sqrt(x) pow 2 = x`,
  ("@binding:real.ml:1833:4:SQRT_POW_2:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
        (x:real) [1] by MESON_TAC [SQRT_WORKS];
|miz}));;

let SQRT_POW2 = Miz3_inline.prove
 (`!x. sqrt(x) pow 2 = x <=> &0 <= x`,
  ("@binding:real.ml:1837:4:SQRT_POW2:0", {miz|!(x:real).
    ((real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
     (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by MESON_TAC [REAL_POW_2; REAL_LE_SQUARE; SQRT_POW_2];
|miz}));;

let SQRT_MUL = Miz3_inline.prove
 (`!x y. sqrt(x * y) = sqrt x * sqrt y`,
  ("@binding:real.ml:1841:4:SQRT_MUL:0", {miz|!(x:real) (y:real).
    (sqrt:real->real) ((real_mul:real->real->real) (x:real) (y:real)) =
    (real_mul:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) [1]
proof
  let x y be real;
  (real_sgn:real->real)
  ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
  ((sqrt:real->real) (y:real))) =
  (real_sgn:real->real) ((real_mul:real->real->real) (x:real) (y:real)) /\
  (real_pow:real->num->real)
  ((real_mul:real->real->real) ((sqrt:real->real) (x:real))
  ((sqrt:real->real) (y:real)))
  2 =
  (real_abs:real->real) ((real_mul:real->real->real) (x:real) (y:real)) [2]
    by REWRITE_TAC [REAL_SGN_MUL; REAL_POW_MUL; SQRT_WORKS_GEN; REAL_ABS_MUL];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_UNIQUE_GEN),2;
|miz}));;

let SQRT_INV = Miz3_inline.prove
 (`!x. sqrt (inv x) = inv(sqrt x)`,
  ("@binding:real.ml:1846:4:SQRT_INV:0", {miz|!(x:real).
    (sqrt:real->real) ((real_inv:real->real) (x:real)) =
    (real_inv:real->real) ((sqrt:real->real) (x:real)) [1]
proof
  let x be real;
  (real_sgn:real->real)
  ((real_inv:real->real) ((sqrt:real->real) (x:real))) =
  (real_sgn:real->real) ((real_inv:real->real) (x:real)) /\
  (real_pow:real->num->real)
  ((real_inv:real->real) ((sqrt:real->real) (x:real)))
  2 =
  (real_abs:real->real) ((real_inv:real->real) (x:real)) [2]
    by REWRITE_TAC [REAL_SGN_INV; REAL_POW_INV; REAL_ABS_INV; SQRT_WORKS_GEN];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_UNIQUE_GEN),2;
|miz}));;

let SQRT_DIV = Miz3_inline.prove
 (`!x y. sqrt (x / y) = sqrt x / sqrt y`,
  ("@binding:real.ml:1851:4:SQRT_DIV:0", {miz|!(x:real) (y:real).
    (sqrt:real->real) ((real_div:real->real->real) (x:real) (y:real)) =
    (real_div:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) [1] by REWRITE_TAC [real_div; SQRT_MUL; SQRT_INV];
|miz}));;

let SQRT_LT_0 = Miz3_inline.prove
 (`!x. &0 < sqrt x <=> &0 < x`,
  ("@binding:real.ml:1855:4:SQRT_LT_0:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((sqrt:real->real) (x:real)) =
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by REWRITE_TAC [GSYM real_gt; GSYM REAL_SGN_EQ; REAL_SGN_SQRT];
|miz}));;

let SQRT_EQ_0 = Miz3_inline.prove
 (`!x. sqrt x = &0 <=> x = &0`,
  ("@binding:real.ml:1859:4:SQRT_EQ_0:0", {miz|!(x:real).
    ((sqrt:real->real) (x:real) = (real_of_num:num->real)0) =
    (x:real) =
    (real_of_num:num->real)0 [1]
proof
  !(x:real).
      ((real_sgn:real->real) ((sqrt:real->real) (x:real)) =
       (real_of_num:num->real)0) =
      (real_sgn:real->real) (x:real) =
      (real_of_num:num->real)0 [2] by REWRITE_TAC [REAL_SGN_SQRT];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_SGN_EQ]),2;
|miz}));;

let SQRT_LE_0 = Miz3_inline.prove
 (`!x. &0 <= sqrt x <=> &0 <= x`,
  ("@binding:real.ml:1863:4:SQRT_LE_0:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sqrt:real->real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1]
proof
  !(x:real).
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((sqrt:real->real) (x:real)) \/
       (sqrt:real->real) (x:real) = (real_of_num:num->real)0) =
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
       (x:real) = (real_of_num:num->real)0) [2]
    by REWRITE_TAC [SQRT_LT_0; SQRT_EQ_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 <= x <=> &0 < x \\/ x = &0")]),2;
|miz}));;

let REAL_ABS_SQRT = Miz3_inline.prove
 (`!x. abs(sqrt x) = sqrt(abs x)`,
  ("@binding:real.ml:1868:4:REAL_ABS_SQRT:0", {miz|!(x:real).
    (real_abs:real->real) ((sqrt:real->real) (x:real)) =
    (sqrt:real->real) ((real_abs:real->real) (x:real)) [1]
proof
  let x be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (sqrt:real->real) (x:real) =
      (sqrt:real->real)
      (if (T:bool) then (x:real) else (real_neg:real->real) (x:real)) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SQRT_NEG]),3;
  ~(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_neg:real->real) ((sqrt:real->real) (x:real)) =
      (sqrt:real->real)
      (if (F:bool) then (x:real) else (real_neg:real->real) (x:real)) [4]
  proof
    assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SQRT_NEG]),5;
  (if (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (sqrt:real->real) (x:real)
   else (real_neg:real->real) ((sqrt:real->real) (x:real))) =
  (sqrt:real->real)
  (if (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (x:real)
   else (real_neg:real->real) (x:real)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs; SQRT_LE_0]),6;
|miz}));;

let SQRT_MONO_LT = Miz3_inline.prove
 (`!x y. x < y ==> sqrt(x) < sqrt(y)`,
  ("@binding:real.ml:1873:4:SQRT_MONO_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real)) [1]
proof
  !(x:real) (y:real).
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real)) [2]
  proof
    let x y be real;
    assume (real_lt:real->real->bool) (x:real) (y:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
        (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_abs:real->real) (y:real)) [5] by REAL_ARITH_TAC;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_abs:real->real) (y:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sqrt:real->real) (y:real)) /\
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2)
    ((real_pow:real->num->real) ((sqrt:real->real) (y:real)) 2) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SQRT_WORKS_GEN; SQRT_LE_0]),4,3,6;
    ?(n:num).
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (y:real)) /\
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) ((sqrt:real->real) (x:real))
        (n:num))
        ((real_pow:real->num->real) ((sqrt:real->real) (y:real))
        (n:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "2")),4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2_REV),4,3,8;
  !(x:real) (y:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) (x:real) (y:real)
      ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(x:real) (y:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (x:real) (y:real)
       ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
           ((sqrt:real->real) (y:real)))
  ==> (!(x:real) (y:real).
           (real_lt:real->real->bool) (x:real) (y:real)
           ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
               ((sqrt:real->real) (y:real))) [10]
  proof
    assume !(x:real) (y:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (x:real) (y:real)
               ==> (real_lt:real->real->bool)
                   ((sqrt:real->real) (x:real))
                   ((sqrt:real->real) (y:real)) [11];
    let x y be real;
    assume (real_lt:real->real->bool) (x:real) (y:real) [12];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real)) [13]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [14];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),11,12,14;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real)) [15]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real) [16];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real)) [17]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (y:real) [18];
        (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
        ((real_of_num:num->real)0) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (y:real)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_NOT_LE; SQRT_LE_0]),11,12,16,18;
        ?(y':real).
            (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
            (y':real) /\
            (real_le:real->real->bool) (y':real)
            ((sqrt:real->real) (y:real)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0")),11,12,16,18,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),11,12,16,18,20;
      ~(real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real)) [21]
      proof
        assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real) [22];
        (real_lt:real->real->bool) (x:real) (y:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             (y:real)
        ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) /\
             (real_lt:real->real->bool)
             ((real_neg:real->real) (y:real))
             ((real_neg:real->real) (x:real))
             ==> (real_lt:real->real->bool)
                 ((real_neg:real->real) ((sqrt:real->real) (y:real)))
                 ((real_neg:real->real) ((sqrt:real->real) (x:real))))
        ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
            ((sqrt:real->real) (y:real)) [23] by REAL_ARITH_TAC;
        ((real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_neg:real->real) (y:real)) /\
         (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
         ((real_neg:real->real) (x:real))
         ==> (real_lt:real->real->bool)
             ((real_neg:real->real) ((sqrt:real->real) (y:real)))
             ((real_neg:real->real) ((sqrt:real->real) (x:real))))
        ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
            ((sqrt:real->real) (y:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),12,16,22,23;
        ((real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_neg:real->real) (y:real)) /\
         (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
         ((real_neg:real->real) (x:real))
         ==> (real_lt:real->real->bool)
             ((sqrt:real->real) ((real_neg:real->real) (y:real)))
             ((sqrt:real->real) ((real_neg:real->real) (x:real))))
        ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
            ((sqrt:real->real) (y:real)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SQRT_NEG]),12,16,22,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "--y:real"; parse_term "--x:real"]))),11,12,16,22,25;
      (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
      ((sqrt:real->real) (y:real)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "&0 <= y")),11,12,16,17,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),11,12,16,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "&0 <= x")),11,12,13,15;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!x y. &0 <= x /\\ x < y ==> sqrt x < sqrt y")
  ASSUME_TAC),9,10;
|miz}));;

let SQRT_MONO_LE = Miz3_inline.prove
 (`!x y. x <= y ==> sqrt(x) <= sqrt(y)`,
  ("@binding:real.ml:1886:4:SQRT_MONO_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real)) [1] by MESON_TAC [REAL_LE_LT; SQRT_MONO_LT];
|miz}));;

let SQRT_MONO_LT_EQ = Miz3_inline.prove
 (`!x y. sqrt(x) < sqrt(y) <=> x < y`,
  ("@binding:real.ml:1890:4:SQRT_MONO_LT_EQ:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) =
    (real_lt:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_NOT_LT; SQRT_MONO_LT; SQRT_MONO_LE];
|miz}));;

let SQRT_MONO_LE_EQ = Miz3_inline.prove
 (`!x y. sqrt(x) <= sqrt(y) <=> x <= y`,
  ("@binding:real.ml:1894:4:SQRT_MONO_LE_EQ:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)) =
    (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_NOT_LT; SQRT_MONO_LT; SQRT_MONO_LE];
|miz}));;

let SQRT_INJ = Miz3_inline.prove
 (`!x y. sqrt(x) = sqrt(y) <=> x = y`,
  ("@binding:real.ml:1898:4:SQRT_INJ:0", {miz|!(x:real) (y:real).
    ((sqrt:real->real) (x:real) = (sqrt:real->real) (y:real)) =
    (x:real) =
    (y:real) [1] by SIMP_TAC [GSYM REAL_LE_ANTISYM; SQRT_MONO_LE_EQ];
|miz}));;

let SQRT_EQ_1 = Miz3_inline.prove
 (`!x. sqrt x = &1 <=> x = &1`,
  ("@binding:real.ml:1902:4:SQRT_EQ_1:0", {miz|!(x:real).
    ((sqrt:real->real) (x:real) = (real_of_num:num->real)1) =
    (x:real) =
    (real_of_num:num->real)1 [1] by MESON_TAC [SQRT_INJ; SQRT_1];
|miz}));;

let SQRT_POS_LT = Miz3_inline.prove
 (`!x. &0 < x ==> &0 < sqrt(x)`,
  ("@binding:real.ml:1906:4:SQRT_POS_LT:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((sqrt:real->real) (x:real)) [1] by MESON_TAC [REAL_LT_LE; SQRT_POS_LE; SQRT_EQ_0];
|miz}));;

let REAL_LE_LSQRT = Miz3_inline.prove
 (`!x y. &0 <= y /\ x <= y pow 2 ==> sqrt(x) <= y`,
  ("@binding:real.ml:1910:4:REAL_LE_LSQRT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) (x:real)
    ((real_pow:real->num->real) (y:real) 2)
    ==> (real_le:real->real->bool) ((sqrt:real->real) (x:real))
        (y:real) [1] by MESON_TAC [SQRT_MONO_LE; REAL_POW_LE; POW_2_SQRT];
|miz}));;

let REAL_LE_RSQRT = Miz3_inline.prove
 (`!x y. x pow 2 <= y ==> x <= sqrt(y)`,
  ("@binding:real.ml:1914:4:REAL_LE_RSQRT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_pow:real->num->real) (x:real) 2)
    (y:real)
    ==> (real_le:real->real->bool) (x:real)
        ((sqrt:real->real) (y:real)) [1] by MESON_TAC
  [REAL_LE_TOTAL;
  SQRT_MONO_LE;
  SQRT_POS_LE;
  REAL_POW_2;
  REAL_LE_SQUARE;
  REAL_LE_TRANS;
  POW_2_SQRT];
|miz}));;

let REAL_LT_LSQRT = Miz3_inline.prove
 (`!x y. &0 <= y /\ x < y pow 2 ==> sqrt x < y`,
  ("@binding:real.ml:1919:4:REAL_LT_LSQRT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_pow:real->num->real) (y:real) 2)
    ==> (real_lt:real->real->bool) ((sqrt:real->real) (x:real))
        (y:real) [1] by MESON_TAC [SQRT_MONO_LT; REAL_POW_LE; POW_2_SQRT];
|miz}));;

let REAL_LT_RSQRT = Miz3_inline.prove
 (`!x y. x pow 2 < y ==> x < sqrt(y)`,
  ("@binding:real.ml:1923:4:REAL_LT_RSQRT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_pow:real->num->real) (x:real) 2)
    (y:real)
    ==> (real_lt:real->real->bool) (x:real)
        ((sqrt:real->real) (y:real)) [1]
proof
  let x y be real;
  assume (real_lt:real->real->bool)
         ((real_pow:real->num->real) (x:real) 2)
         (y:real) [2];
  (real_lt:real->real->bool)
  ((sqrt:real->real) ((real_pow:real->num->real) (x:real) 2))
  ((sqrt:real->real) (y:real)) [3]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SQRT_MONO_LT),2,2;
  (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
  ((sqrt:real->real) (y:real)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM POW_2_SQRT_ABS]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "abs x < a ==> x < a"))),2,4;
|miz}));;

let SQRT_EVEN_POW2 = Miz3_inline.prove
 (`!n. EVEN n ==> (sqrt(&2 pow n) = &2 pow (n DIV 2))`,
  ("@binding:real.ml:1929:4:SQRT_EVEN_POW2:0", {miz|!(n:num).
    (EVEN:num->bool) (n:num)
    ==> (sqrt:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) =
        (real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) DIV 2) [1]
proof
  !(n:num) (m:num).
      (n:num) = 2 * (m:num)
      ==> (sqrt:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (2 * (m:num))) =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (m:num) [2]
    by MESON_TAC [SQRT_UNIQUE; REAL_POW_POW; MULT_SYM; REAL_POW_LE; REAL_POS];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; DIV_MULT; ARITH_EQ]),2;
|miz}));;

let REAL_DIV_SQRT = Miz3_inline.prove
 (`!x. &0 <= x ==> x / sqrt(x) = sqrt(x)`,
  ("@binding:real.ml:1934:4:REAL_DIV_SQRT:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_div:real->real->real) (x:real)
        ((sqrt:real->real) (x:real)) =
        (sqrt:real->real) (x:real) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_div:real->real->real) (x:real)
          ((sqrt:real->real) (x:real)) =
          (sqrt:real->real) (x:real) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    (x:real) =
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SQRT_POW_2; REAL_LT_IMP_LE]),3;
    (real_div:real->real->real) (x:real) ((sqrt:real->real) (x:real)) =
    (sqrt:real->real) (x:real) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_EQ_LDIV_EQ; SQRT_POS_LT; GSYM REAL_POW_2]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),3,5;
  !(x:real).
      (real_of_num:num->real)0 = (x:real)
      ==> (real_div:real->real->real) (x:real)
          ((sqrt:real->real) (x:real)) =
          (sqrt:real->real) (x:real) [6]
  proof
    let x be real;
    assume (real_of_num:num->real)0 = (x:real) [7];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [SQRT_0; real_div; REAL_MUL_LZERO]),7;
  !(x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
      (real_of_num:num->real)0 = (x:real)
      ==> (real_div:real->real->real) (x:real)
          ((sqrt:real->real) (x:real)) =
          (sqrt:real->real) (x:real) [8]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LT]),8;
|miz}));;

let REAL_RSQRT_LE = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y /\ x <= sqrt y ==> x pow 2 <= y`,
  ("@binding:real.ml:1941:4:REAL_RSQRT_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
    (real_le:real->real->bool) (x:real) ((sqrt:real->real) (y:real))
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) (x:real) 2)
        (y:real) [1] by MESON_TAC [REAL_POW_LE2; SQRT_POW_2];
|miz}));;

let REAL_LSQRT_LE = Miz3_inline.prove
 (`!x y. &0 <= x /\ sqrt x <= y ==> x <= y pow 2`,
  ("@binding:real.ml:1945:4:REAL_LSQRT_LE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((sqrt:real->real) (x:real)) (y:real)
    ==> (real_le:real->real->bool) (x:real)
        ((real_pow:real->num->real) (y:real) 2) [1] by MESON_TAC [REAL_POW_LE2; SQRT_POS_LE; REAL_LE_TRANS; SQRT_POW_2];
|miz}));;

let REAL_SQRT_POW_2 = Miz3_inline.prove
 (`!x. sqrt x pow 2 = abs x`,
  ("@binding:real.ml:1949:4:REAL_SQRT_POW_2:0", {miz|!(x:real).
    (real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2 =
    (real_abs:real->real) (x:real) [1] by REWRITE_TAC [SQRT_WORKS_GEN];
|miz}));;

let REAL_ABS_LE_SQRT_POS = Miz3_inline.prove
 (`!x y. &0 <= x /\ &0 <= y ==> abs(sqrt x - sqrt y) <= sqrt(abs(x - y))`,
  ("@binding:real.ml:1953:4:REAL_ABS_LE_SQRT_POS:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real))))
        ((sqrt:real->real)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (y:real)))) [1]
proof
  !(x:real) (y:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real))))
          ((sqrt:real->real)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real)))) [2]
  proof
    let x y be real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sqrt:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((sqrt:real->real) (y:real)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SQRT_POS_LE]),4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= x /\\ &0 <= y ==> abs(x - y) <= abs(x + y)"))),4,3,5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),4,3,6;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))))
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real))))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),4,3,7;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) ((sqrt:real->real) (x:real)) 2)
    ((real_pow:real->num->real) ((sqrt:real->real) (y:real)) 2)))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SQRT_POW_2; REAL_LE_REFL]),4,3;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [GSYM REAL_ABS_MUL;
  REAL_ARITH (parse_term "(x - y:real) * (x + y) = x pow 2 - y pow 2")]),4,3,9;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))))
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real))))) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_add:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,10;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real)))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [12] by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC REAL_LE_TRANS
  (parse_term "abs(sqrt x - sqrt y) * abs(sqrt x + sqrt y)")),4,3,11;
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
     ((sqrt:real->real) (y:real))))
    2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW_2]),4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_RSQRT),4,3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_ABS_LE_SQRT = Miz3_inline.prove
 (`!x y. abs(sqrt x - sqrt y) <= sqrt(&2 * abs(x - y))`,
  ("@binding:real.ml:1967:4:REAL_ABS_LE_SQRT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
    ((sqrt:real->real) (y:real))))
    ((sqrt:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real))))) [1]
proof
  !(x:real) (y:real).
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
      ((sqrt:real->real) (y:real))))
      ((sqrt:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real))))) =
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((sqrt:real->real) (y:real))
      ((sqrt:real->real) (x:real))))
      ((sqrt:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (y:real) (x:real))))) [2]
    by REWRITE_TAC [REAL_ABS_SUB];
  !(x:real) (y:real).
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real))))
          ((sqrt:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real))))) [3]
  proof
    let x y be real;
    assume (real_le:real->real->bool) (x:real) (y:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (y:real))))) [5]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [6];
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real) [7] by REAL_ARITH_TAC;
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,6,7;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
      ((sqrt:real->real) (y:real))))
      ((sqrt:real->real)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_ABS_LE_SQRT_POS),4,6,8;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
      ((sqrt:real->real) (y:real))))
      ((sqrt:real->real)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))) /\
      (real_le:real->real->bool)
      ((sqrt:real->real)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real))))
      ((sqrt:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real))))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SQRT_MONO_LE_EQ; REAL_ARITH (parse_term "abs x <= &2 * abs x")]),4,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "sqrt(abs(x - y))")),4,6,10;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (y:real))))) [11]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real) [12];
      (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real))))
          ((sqrt:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real))))) [13]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (y:real) [14];
        (real_le:real->real->bool) (x:real) (y:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_abs:real->real) (x:real))
             ((real_abs:real->real) (y:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real)
             ((real_neg:real->real) ((sqrt:real->real) (x:real)))
            ((sqrt:real->real) (y:real)))))
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real) ((sqrt:real->real) (y:real))
            ((sqrt:real->real) (x:real)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_sub:real->real->real) (y:real) (x:real))) [15]
          by REAL_ARITH_TAC;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((real_add:real->real->real) ((real_abs:real->real) (x:real))
         ((real_abs:real->real) (y:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_neg:real->real) ((sqrt:real->real) (x:real)))
        ((sqrt:real->real) (y:real)))))
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real) ((sqrt:real->real) (y:real))
            ((sqrt:real->real) (x:real)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_sub:real->real->real) (y:real) (x:real))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,12,14,15;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((real_add:real->real->real)
          ((real_abs:real->real) ((real_neg:real->real) (x:real)))
         ((real_abs:real->real) (y:real)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((sqrt:real->real) ((real_neg:real->real) (x:real)))
        ((sqrt:real->real) (y:real)))))
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_abs:real->real) (y:real))
             ((real_abs:real->real) (x:real)))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real) ((sqrt:real->real) (y:real))
            ((sqrt:real->real) (x:real)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_sub:real->real->real) (y:real) (x:real))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SQRT_NEG; REAL_ABS_NEG]),4,12,14,16;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((real_add:real->real->real)
          ((real_pow:real->num->real)
           ((sqrt:real->real) ((real_neg:real->real) (x:real)))
          2)
         ((real_pow:real->num->real) ((sqrt:real->real) (y:real)) 2))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((sqrt:real->real) ((real_neg:real->real) (x:real)))
        ((sqrt:real->real) (y:real)))))
        ==> (real_le:real->real->bool)
            ((real_sub:real->real->real)
             ((real_add:real->real->real)
              ((real_pow:real->num->real) ((sqrt:real->real) (y:real))
              2)
             ((real_pow:real->num->real) ((sqrt:real->real) (x:real))
             2))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real) ((sqrt:real->real) (y:real))
            ((sqrt:real->real) (x:real)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_sub:real->real->real) (y:real) (x:real))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_SQRT_POW_2]),4,12,14,17;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real)
          ((sqrt:real->real) ((real_neg:real->real) (x:real)))
         ((sqrt:real->real) (y:real)))
        2)
        ==> (real_le:real->real->bool)
            ((real_pow:real->num->real)
             ((real_sub:real->real->real) ((sqrt:real->real) (y:real))
             ((sqrt:real->real) (x:real)))
            2)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_sub:real->real->real) (y:real) (x:real))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term "(x - y:real) pow 2 = (x pow 2 + y pow 2) - &2 * x * y")]),4,12,14,18;
        (real_le:real->real->bool)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real) ((sqrt:real->real) (y:real))
         ((sqrt:real->real) (x:real)))
        2)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_sub:real->real->real) (y:real) (x:real))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "sqrt(--x) - sqrt y") REAL_LE_POW_2)),4,12,14,19;
        (real_le:real->real->bool)
        ((real_sub:real->real->real) ((sqrt:real->real) (y:real))
        ((sqrt:real->real) (x:real)))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_sub:real->real->real) (y:real) (x:real)))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RSQRT),4,12,14,20;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
        ((sqrt:real->real) (y:real))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (y:real))))) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [SQRT_LE_0;
  REAL_ARITH (parse_term "~(&0 <= x) /\\ &0 <= y ==> abs(x - y) = y - x")]),4,12,14,21;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,12,14,22;
      ~(real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
          ((sqrt:real->real) (y:real))))
          ((sqrt:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real))))) [23]
      proof
        assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real) [24];
        (real_le:real->real->bool) (x:real) (y:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real)
        ==> ~(real_le:real->real->bool) ((real_of_num:num->real)0)
             (y:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real) (x:real)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_neg:real->real) (y:real)) [25] by REAL_ARITH_TAC;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (y:real)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,12,24,25;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((sqrt:real->real) ((real_neg:real->real) (x:real)))
        ((sqrt:real->real) ((real_neg:real->real) (y:real)))))
        ((sqrt:real->real)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_ABS_LE_SQRT_POS),4,12,24,26;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((sqrt:real->real) ((real_neg:real->real) (x:real)))
        ((sqrt:real->real) ((real_neg:real->real) (y:real)))))
        ((sqrt:real->real)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real))))) /\
        (real_le:real->real->bool)
        ((sqrt:real->real)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real)))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real)))))) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SQRT_MONO_LE_EQ; REAL_ARITH (parse_term "abs x <= &2 * abs x")]),4,12,24,27;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((sqrt:real->real) ((real_neg:real->real) (x:real)))
        ((sqrt:real->real) ((real_neg:real->real) (y:real)))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real)))))) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "sqrt(abs(--x - --y))")),4,12,24,28;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_neg:real->real) ((sqrt:real->real) (x:real)))
        ((real_neg:real->real) ((sqrt:real->real) (y:real)))))
        ((sqrt:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (y:real)))))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM SQRT_NEG]),4,12,24,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "abs(x - y) = abs(--x - --y)")]),4,12,24,30;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
      ((sqrt:real->real) (y:real))))
      ((sqrt:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real))))) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "&0 <= y")),4,12,13,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),4,12,31;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "&0 <= x")),4,5,11;
  (!(x:real) (y:real).
       (real_le:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
       ((sqrt:real->real) (y:real))))
       ((sqrt:real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (x:real) (y:real))))) =
       (real_le:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) ((sqrt:real->real) (y:real))
       ((sqrt:real->real) (x:real))))
       ((sqrt:real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (y:real) (x:real)))))) /\
  (!(x:real) (y:real).
       (real_le:real->real->bool) (x:real) (y:real)
       ==> (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) ((sqrt:real->real) (x:real))
           ((sqrt:real->real) (y:real))))
           ((sqrt:real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (y:real)))))) [33]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_WLOG_LE),33;
|miz}));;

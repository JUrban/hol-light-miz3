(* ========================================================================= *)
(* Complex transcendental functions.                                         *)
(* ========================================================================= *)

needs "Library/transc.ml";;
needs "Library/floor.ml";;
needs "Complex/complexnumbers.ml";;

unparse_as_infix "exp";;
remove_interface "exp";;

(* ------------------------------------------------------------------------- *)
(* Complex square roots.                                                     *)
(* ------------------------------------------------------------------------- *)

let csqrt = new_definition
  `csqrt(z) = if Im(z) = &0 then
                if &0 <= Re(z) then complex(sqrt(Re(z)),&0)
                else complex(&0,sqrt(--Re(z)))
              else complex(sqrt((norm(z) + Re(z)) / &2),
                           (Im(z) / abs(Im(z))) *
                           sqrt((norm(z) - Re(z)) / &2))`;;

let COMPLEX_NORM_GE_RE_IM = Miz3_inline.prove
 (`!z. abs(Re(z)) <= norm(z) /\ abs(Im(z)) <= norm(z)`,
  ("@binding:Complex/complex_transc.ml:24:4:COMPLEX_NORM_GE_RE_IM:0", {miz|!(z:complex).
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Re:complex->real) (z:complex)))
    ((complex_norm:complex->real) (z:complex)) /\
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Im:complex->real) (z:complex)))
    ((complex_norm:complex->real) (z:complex)) [1]
proof
  let z be complex;
  (real_le:real->real->bool)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)) [2]
    by ASM_SIMP_TAC [REAL_LE_ADDR; REAL_LE_ADDL; REAL_POW_2; REAL_LE_SQUARE];
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_MONO_LE),2;
  (real_le:real->real->bool)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)) [4]
    from ASM_SIMP_TAC [REAL_LE_ADDR; REAL_LE_ADDL; REAL_POW_2; REAL_LE_SQUARE];
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_MONO_LE),4;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) /\
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))) [6]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,5;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2))
  ((complex_norm:complex->real) (z:complex)) /\
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
  ((complex_norm:complex->real) (z:complex)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM POW_2_SQRT_ABS]),7;
|miz}));;

let CSQRT = Miz3_inline.prove
 (`!z. csqrt(z) pow 2 = z`,
  ("@binding:Complex/complex_transc.ml:32:4:CSQRT:0", {miz|!(z:complex).
    (complex_pow:complex->num->complex)
    ((csqrt:complex->complex) (z:complex))
    2 =
    (z:complex) [1]
proof
  let z be complex;
  (Im:complex->real) (z:complex) = (real_of_num:num->real)0
  ==> (complex_mul:complex->complex->complex)
      (if (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((Re:complex->real) (z:complex))
       then (complex:real#real->complex)
            ((sqrt:real->real) ((Re:complex->real) (z:complex)),
             (real_of_num:num->real)0)
       else (complex:real#real->complex)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_neg:real->real) ((Re:complex->real) (z:complex)))))
      (if (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((Re:complex->real) (z:complex))
       then (complex:real#real->complex)
            ((sqrt:real->real) ((Re:complex->real) (z:complex)),
             (real_of_num:num->real)0)
       else (complex:real#real->complex)
            ((real_of_num:num->real)0,
             (sqrt:real->real)
             ((real_neg:real->real) ((Re:complex->real) (z:complex))))) =
      (z:complex) [2]
  proof
    assume (Im:complex->real) (z:complex) = (real_of_num:num->real)0 [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((Re:complex->real) (z:complex))
    ==> (complex_mul:complex->complex->complex)
        ((complex:real#real->complex)
        ((sqrt:real->real) ((Re:complex->real) (z:complex)),
         (real_of_num:num->real)0))
        ((complex:real#real->complex)
        ((sqrt:real->real) ((Re:complex->real) (z:complex)),
         (real_of_num:num->real)0)) =
        (z:complex) [4]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((Re:complex->real) (z:complex)) [5];
      (real_pow:real->num->real)
      ((sqrt:real->real) ((Re:complex->real) (z:complex)))
      2 =
      (Re:complex->real) (z:complex) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SQRT_POW_2; REAL_ARITH (parse_term "~(&0 <= x) ==> &0 <= --x")]),3,5;
      (real_mul:real->real->real)
      ((sqrt:real->real) ((Re:complex->real) (z:complex)))
      ((sqrt:real->real) ((Re:complex->real) (z:complex))) =
      (Re:complex->real) (z:complex) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NEG_EQ; GSYM REAL_POW_2]),3,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [CX_DEF;
  complex_mul;
  RE;
  IM;
  REAL_MUL_RZERO;
  REAL_MUL_LZERO;
  REAL_SUB_LZERO;
  REAL_SUB_RZERO;
  REAL_ADD_LID;
  COMPLEX_EQ]),3,5,7;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((Re:complex->real) (z:complex))
    ==> (complex_mul:complex->complex->complex)
        ((complex:real#real->complex)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_neg:real->real) ((Re:complex->real) (z:complex)))))
        ((complex:real#real->complex)
        ((real_of_num:num->real)0,
         (sqrt:real->real)
         ((real_neg:real->real) ((Re:complex->real) (z:complex))))) =
        (z:complex) [8]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((Re:complex->real) (z:complex)) [9];
      (real_pow:real->num->real)
      ((sqrt:real->real)
      ((real_neg:real->real) ((Re:complex->real) (z:complex))))
      2 =
      (real_neg:real->real) ((Re:complex->real) (z:complex)) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SQRT_POW_2; REAL_ARITH (parse_term "~(&0 <= x) ==> &0 <= --x")]),3,9;
      (real_neg:real->real)
      ((real_mul:real->real->real)
       ((sqrt:real->real)
       ((real_neg:real->real) ((Re:complex->real) (z:complex))))
      ((sqrt:real->real)
      ((real_neg:real->real) ((Re:complex->real) (z:complex))))) =
      (Re:complex->real) (z:complex) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NEG_EQ; GSYM REAL_POW_2]),3,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [CX_DEF;
  complex_mul;
  RE;
  IM;
  REAL_MUL_RZERO;
  REAL_MUL_LZERO;
  REAL_SUB_LZERO;
  REAL_SUB_RZERO;
  REAL_ADD_LID;
  COMPLEX_EQ]),3,9,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,8;
  ~((Im:complex->real) (z:complex) = (real_of_num:num->real)0)
  ==> (complex_mul:complex->complex->complex)
      ((complex:real#real->complex)
      ((sqrt:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2)),
       (real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       ((sqrt:real->real)
       ((real_div:real->real->real)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2)))))
      ((complex:real#real->complex)
      ((sqrt:real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2)),
       (real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       ((sqrt:real->real)
       ((real_div:real->real->real)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2))))) =
      (z:complex) [12]
  proof
    assume ~((Im:complex->real) (z:complex) = (real_of_num:num->real)0) [13];
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Re:complex->real) (z:complex)))
    ((complex_norm:complex->real) (z:complex)) /\
    (real_le:real->real->bool)
    ((real_abs:real->real) ((Im:complex->real) (z:complex)))
    ((complex_norm:complex->real) (z:complex))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex))) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex))) [14]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),13;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((complex_norm:complex->real) (z:complex))
    ((Re:complex->real) (z:complex))) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((complex_norm:complex->real) (z:complex))
    ((Re:complex->real) (z:complex))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "z:complex") COMPLEX_NORM_GE_RE_IM)),13,14;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((complex_norm:complex->real) (z:complex))
    ((Re:complex->real) (z:complex)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
    ==> (complex:real#real->complex)
        ((real_sub:real->real->real)
         ((real_pow:real->num->real)
          ((sqrt:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((complex_norm:complex->real) (z:complex))
           ((Re:complex->real) (z:complex)))
          ((real_of_num:num->real)2)))
         2)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((Im:complex->real) (z:complex))
           ((real_abs:real->real) ((Im:complex->real) (z:complex))))
          2)
         ((real_pow:real->num->real)
          ((sqrt:real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((complex_norm:complex->real) (z:complex))
           ((Re:complex->real) (z:complex)))
          ((real_of_num:num->real)2)))
         2)),
         (real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_div:real->real->real) ((Im:complex->real) (z:complex))
          ((real_abs:real->real) ((Im:complex->real) (z:complex))))
         ((real_mul:real->real->real)
          ((sqrt:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((complex_norm:complex->real) (z:complex))
           ((Re:complex->real) (z:complex)))
          ((real_of_num:num->real)2)))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((complex_norm:complex->real) (z:complex))
          ((Re:complex->real) (z:complex)))
         ((real_of_num:num->real)2)))))) =
        (z:complex) [16]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_sub:real->real->real)
              ((complex_norm:complex->real) (z:complex))
             ((Re:complex->real) (z:complex))) [17];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_add:real->real->real)
              ((complex_norm:complex->real) (z:complex))
             ((Re:complex->real) (z:complex))) [18];
      (real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((real_of_num:num->real)1) =
      (Re:complex->real) (z:complex) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_MUL_RID]),13,18,17;
      (real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_inv:real->real) ((real_of_num:num->real)2))) =
      (Re:complex->real) (z:complex) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),13,18,17,19;
      (real_mul:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((real_of_num:num->real)2))
      ((real_inv:real->real) ((real_of_num:num->real)2)) =
      (Re:complex->real) (z:complex) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),13,18,17,20;
      (real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex))))
      ((real_inv:real->real) ((real_of_num:num->real)2)) =
      (Re:complex->real) (z:complex) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(m + r) - (m - r) = r * &2")]),13,18,17,21;
      (real_sub:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))) =
      (Re:complex->real) (z:complex) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID; GSYM REAL_SUB_RDISTRIB]),13,18,17,22;
      (real_sub:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_div:real->real->real) ((Im:complex->real) (z:complex))
        ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       2)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))) =
      (Re:complex->real) (z:complex) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_DIV; REAL_POW2_ABS; REAL_POW_EQ_0; REAL_DIV_REFL]),13,18,17,23;
      (real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((real_div:real->real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))
      ((real_abs:real->real) ((Im:complex->real) (z:complex)))) =
      (Im:complex->real) (z:complex) [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_DIV_REFL; REAL_ABS_ZERO; REAL_MUL_RID]),13,18,17;
      (real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))
      ((real_inv:real->real)
      ((real_abs:real->real) ((Im:complex->real) (z:complex)))))) =
      (Im:complex->real) (z:complex) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID; GSYM real_div]),13,18,17,25;
      (real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_inv:real->real) ((real_of_num:num->real)2)))
      ((real_mul:real->real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))
      ((real_inv:real->real)
      ((real_abs:real->real) ((Im:complex->real) (z:complex)))))) =
      (Im:complex->real) (z:complex) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),13,18,17,26;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((real_mul:real->real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))
      ((real_inv:real->real) ((real_of_num:num->real)2)))) =
      (Im:complex->real) (z:complex) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC
     (parse_term "&2 * (i * a') * a * h = i * (&2 * h) * a * a'")]),13,18,17,27;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((real_abs:real->real)
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((real_inv:real->real) ((real_of_num:num->real)2))))) =
      (Im:complex->real) (z:complex) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM]),13,18,17,28;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real) ((real_of_num:num->real)2)))
      2))) =
      (Im:complex->real) (z:complex) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POW_2_SQRT_ABS]),13,18,17,29;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
         2)
        ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2))
      ((real_pow:real->num->real)
       ((real_inv:real->real) ((real_of_num:num->real)2))
      2)))) =
      (Im:complex->real) (z:complex) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_SUB; GSYM REAL_POW_MUL]),13,18,17,30;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_pow:real->num->real)
         ((sqrt:real->real)
         ((real_add:real->real->real)
          ((real_pow:real->num->real) ((Re:complex->real) (z:complex))
          2)
         ((real_pow:real->num->real) ((Im:complex->real) (z:complex))
         2)))
        2)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2))
      ((real_pow:real->num->real)
       ((real_inv:real->real) ((real_of_num:num->real)2))
      2)))) =
      (Im:complex->real) (z:complex) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [SQRT_POW_2; REAL_LE_ADD; REWRITE_RULE [GSYM REAL_POW_2] REAL_LE_SQUARE]),13,18,17,31;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((complex_norm:complex->real) (z:complex)))
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((Re:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)2))
      ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
      (Im:complex->real) (z:complex) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [complex_norm; GSYM REAL_POW_2]),13,18,17,32;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex))))
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)2))
      ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
      (Im:complex->real) (z:complex) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_DIFFSQ]),13,18,17,33;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_inv:real->real)
       ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_inv:real->real) ((real_of_num:num->real)2)))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
      (Im:complex->real) (z:complex) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC (parse_term "(a * b) * a' * b = (a * a') * (b * b:real)")]),13,18,17,34;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))))) =
      (Im:complex->real) (z:complex) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div]),13,18,17,35;
      (real_sub:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_div:real->real->real) ((Im:complex->real) (z:complex))
        ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       2)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))) =
      (Re:complex->real) (z:complex) /\
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      ((sqrt:real->real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2))
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))))) =
      (Im:complex->real) (z:complex) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),13,18,17,24,36;
      (complex:real#real->complex)
      ((real_sub:real->real->real)
       ((real_div:real->real->real)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2))
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((Im:complex->real) (z:complex))
         ((real_abs:real->real) ((Im:complex->real) (z:complex))))
        2)
       ((real_div:real->real->real)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2))),
       (real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real)
        ((real_div:real->real->real) ((Im:complex->real) (z:complex))
        ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       ((sqrt:real->real)
       ((real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((complex_norm:complex->real) (z:complex))
         ((Re:complex->real) (z:complex)))
        ((real_of_num:num->real)2))
       ((real_div:real->real->real)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2)))))) =
      (z:complex) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_EQ; RE; IM]),13,18,17,37;
      (complex:real#real->complex)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((sqrt:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((complex_norm:complex->real) (z:complex))
         ((Re:complex->real) (z:complex)))
        ((real_of_num:num->real)2)))
       2)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((Im:complex->real) (z:complex))
         ((real_abs:real->real) ((Im:complex->real) (z:complex))))
        2)
       ((real_pow:real->num->real)
        ((sqrt:real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((complex_norm:complex->real) (z:complex))
         ((Re:complex->real) (z:complex)))
        ((real_of_num:num->real)2)))
       2)),
       (real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real)
        ((real_div:real->real->real) ((Im:complex->real) (z:complex))
        ((real_abs:real->real) ((Im:complex->real) (z:complex))))
       ((real_mul:real->real->real)
        ((sqrt:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((complex_norm:complex->real) (z:complex))
         ((Re:complex->real) (z:complex)))
        ((real_of_num:num->real)2)))
       ((sqrt:real->real)
       ((real_div:real->real->real)
        ((real_sub:real->real->real)
         ((complex_norm:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
       ((real_of_num:num->real)2)))))) =
      (z:complex) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS; GSYM SQRT_MUL; SQRT_POW_2]),13,18,17,38;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),13,18,17,39;
    (complex:real#real->complex)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     2)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      2)
     ((real_pow:real->num->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     2)),
     (real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((Im:complex->real) (z:complex))
      ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)))))) =
    (z:complex) [40] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_le:real->real->bool) ((real_of_num:num->real)0)\n((real_add:real->real->real) ((complex_norm:complex->real) (z:complex))\n((Re:complex->real) (z:complex))) /\\\n(real_le:real->real->bool) ((real_of_num:num->real)0)\n((real_sub:real->real->real) ((complex_norm:complex->real) (z:complex))\n((Re:complex->real) (z:complex)))")
  STRIP_ASSUME_TAC),13,15,16;
    (complex:real#real->complex)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      ((real_div:real->real->real) ((Im:complex->real) (z:complex))
      ((real_abs:real->real) ((Im:complex->real) (z:complex)))))
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))),
     (real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((Im:complex->real) (z:complex))
      ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)))))) =
    (z:complex) [41]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_2]),13,40;
    (complex:real#real->complex)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))))
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((Im:complex->real) (z:complex))
      ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))),
     (real_add:real->real->real)
     ((real_mul:real->real->real)
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2)))
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((Im:complex->real) (z:complex))
      ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)))))
     ((real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((Im:complex->real) (z:complex))
       ((real_abs:real->real) ((Im:complex->real) (z:complex))))
      ((sqrt:real->real)
      ((real_div:real->real->real)
       ((real_sub:real->real->real)
        ((complex_norm:complex->real) (z:complex))
       ((Re:complex->real) (z:complex)))
      ((real_of_num:num->real)2))))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))) =
    (z:complex) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(s * s - (i * s') * (i * s') = s * s - (i * i) * (s' * s')) /\\\n    (s * i * s' + (i * s')* s = &2 * i * s * s')")]),13,41;
    (complex_mul:complex->complex->complex)
    ((complex:real#real->complex)
    ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)),
     (real_mul:real->real->real)
     ((real_div:real->real->real) ((Im:complex->real) (z:complex))
     ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)))))
    ((complex:real#real->complex)
    ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2)),
     (real_mul:real->real->real)
     ((real_div:real->real->real) ((Im:complex->real) (z:complex))
     ((real_abs:real->real) ((Im:complex->real) (z:complex))))
     ((sqrt:real->real)
     ((real_div:real->real->real)
      ((real_sub:real->real->real)
       ((complex_norm:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
     ((real_of_num:num->real)2))))) =
    (z:complex) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [complex_mul; RE; IM]),13,42;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),13,43;
  (complex_mul:complex->complex->complex)
  (if (Im:complex->real) (z:complex) = (real_of_num:num->real)0
   then if (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((Re:complex->real) (z:complex))
        then (complex:real#real->complex)
             ((sqrt:real->real) ((Re:complex->real) (z:complex)),
              (real_of_num:num->real)0)
        else (complex:real#real->complex)
             ((real_of_num:num->real)0,
              (sqrt:real->real)
              ((real_neg:real->real) ((Re:complex->real) (z:complex))))
   else (complex:real#real->complex)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((complex_norm:complex->real) (z:complex))
          ((Re:complex->real) (z:complex)))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real) ((Im:complex->real) (z:complex))
         ((real_abs:real->real) ((Im:complex->real) (z:complex))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((complex_norm:complex->real) (z:complex))
          ((Re:complex->real) (z:complex)))
         ((real_of_num:num->real)2)))))
  (if (Im:complex->real) (z:complex) = (real_of_num:num->real)0
   then if (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((Re:complex->real) (z:complex))
        then (complex:real#real->complex)
             ((sqrt:real->real) ((Re:complex->real) (z:complex)),
              (real_of_num:num->real)0)
        else (complex:real#real->complex)
             ((real_of_num:num->real)0,
              (sqrt:real->real)
              ((real_neg:real->real) ((Re:complex->real) (z:complex))))
   else (complex:real#real->complex)
        ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real)
           ((complex_norm:complex->real) (z:complex))
          ((Re:complex->real) (z:complex)))
         ((real_of_num:num->real)2)),
         (real_mul:real->real->real)
         ((real_div:real->real->real) ((Im:complex->real) (z:complex))
         ((real_abs:real->real) ((Im:complex->real) (z:complex))))
         ((sqrt:real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((complex_norm:complex->real) (z:complex))
          ((Re:complex->real) (z:complex)))
         ((real_of_num:num->real)2))))) =
  (z:complex) [44] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_POW_2; csqrt]),44;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex exponential.                                                      *)
(* ------------------------------------------------------------------------- *)

let cexp = new_definition
 `cexp z = Cx(exp(Re z)) * complex(cos(Im z),sin(Im z))`;;

let CX_CEXP = Miz3_inline.prove
 (`!x. Cx(exp x) = cexp(Cx x)`,
  ("@binding:Complex/complex_transc.ml:81:4:CX_CEXP:0", {miz|forall x. Cx (exp x) = cexp (Cx x) by (REWRITE_TAC [cexp; CX_DEF; RE; IM; SIN_0; COS_0] THEN REWRITE_TAC [GSYM CX_DEF; GSYM CX_MUL; REAL_MUL_RID]);
|miz}));;

let CEXP_0 = Miz3_inline.prove
 (`cexp(Cx(&0)) = Cx(&1)`,
  ("@binding:Complex/complex_transc.ml:86:4:CEXP_0:0", {miz|cexp (Cx (&0)) = Cx (&1) by REWRITE_TAC [GSYM CX_CEXP; REAL_EXP_0];
|miz}));;

let CEXP_ADD = Miz3_inline.prove
 (`!w z. cexp(w + z) = cexp(w) * cexp(z)`,
  ("@binding:Complex/complex_transc.ml:90:4:CEXP_ADD:0", {miz|forall w z. cexp (w + z) = cexp w * cexp z
proof
  forall w z.
      exp (Re w + Re z) * cos (Im w + Im z) - &0 * sin (Im w + Im z) =
      (exp (Re w) * cos (Im w) - &0 * sin (Im w)) *
      (exp (Re z) * cos (Im z) - &0 * sin (Im z)) -
      (exp (Re w) * sin (Im w) + &0 * cos (Im w)) *
      (exp (Re z) * sin (Im z) + &0 * cos (Im z)) /\
      exp (Re w + Re z) * sin (Im w + Im z) + &0 * cos (Im w + Im z) =
      (exp (Re w) * cos (Im w) - &0 * sin (Im w)) *
      (exp (Re z) * sin (Im z) + &0 * cos (Im z)) +
      (exp (Re w) * sin (Im w) + &0 * cos (Im w)) *
      (exp (Re z) * cos (Im z) - &0 * sin (Im z)) [sufficient] by (REWRITE_TAC [REAL_EXP_ADD; SIN_ADD; COS_ADD] THEN CONV_TAC REAL_RING);
qed by REWRITE_TAC [COMPLEX_EQ; cexp; complex_mul; complex_add; RE; IM; CX_DEF], sufficient;
|miz}));;

let CEXP_MUL = Miz3_inline.prove
 (`!n z. cexp(Cx(&n) * z) = cexp(z) pow n`,
  ("@binding:Complex/complex_transc.ml:95:4:CEXP_MUL:0", {miz|!(n:num) (z:complex).
    (cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
    (z:complex)) =
    (complex_pow:complex->num->complex)
    ((cexp:complex->complex) (z:complex))
    (n:num) [1]
proof
  !(z:complex).
      (cexp:complex->complex)
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)0))
      (z:complex)) =
      (Cx:real->complex) ((real_of_num:num->real)1) [2]
    by REWRITE_TAC [COMPLEX_MUL_LZERO; CEXP_0];
  !(z:complex).
      (cexp:complex->complex)
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)0))
      (z:complex)) =
      (complex_pow:complex->num->complex)
      ((cexp:complex->complex) (z:complex))
      0 [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_pow]),2;
  !(n:num).
      (!(z:complex).
           (cexp:complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
           (z:complex)) =
           (complex_pow:complex->num->complex)
           ((cexp:complex->complex) (z:complex))
           (n:num))
      ==> (!(z:complex).
               (cexp:complex->complex)
               ((complex_mul:complex->complex->complex)
                ((Cx:real->complex)
                ((real_of_num:num->real)((SUC:num->num) (n:num))))
               (z:complex)) =
               (complex_pow:complex->num->complex)
               ((cexp:complex->complex) (z:complex))
               ((SUC:num->num) (n:num))) [4]
  proof
    let n be num;
    assume !(z:complex).
               (cexp:complex->complex)
               ((complex_mul:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
               (z:complex)) =
               (complex_pow:complex->num->complex)
               ((cexp:complex->complex) (z:complex))
               (n:num) [5];
    !(z:complex).
        (complex_mul:complex->complex->complex)
        ((complex_pow:complex->num->complex)
         ((cexp:complex->complex) (z:complex))
        (n:num))
        ((cexp:complex->complex) (z:complex)) =
        (complex_mul:complex->complex->complex)
        ((cexp:complex->complex) (z:complex))
        ((complex_pow:complex->num->complex)
         ((cexp:complex->complex) (z:complex))
        (n:num)) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_MUL_AC]),5;
    !(z:complex).
        (cexp:complex->complex)
        ((complex_add:complex->complex->complex)
         ((complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
         (z:complex))
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex) ((real_of_num:num->real)1))
        (z:complex))) =
        (complex_mul:complex->complex->complex)
        ((cexp:complex->complex) (z:complex))
        ((complex_pow:complex->num->complex)
         ((cexp:complex->complex) (z:complex))
        (n:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [CEXP_ADD; COMPLEX_MUL_LID]),5,6;
    !(z:complex).
        (cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex)
         ((real_of_num:num->real)((SUC:num->num) (n:num))))
        (z:complex)) =
        (complex_mul:complex->complex->complex)
        ((cexp:complex->complex) (z:complex))
        ((complex_pow:complex->num->complex)
         ((cexp:complex->complex) (z:complex))
        (n:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; COMPLEX_ADD_RDISTRIB; CX_ADD]),5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [complex_pow]),5,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let CEXP_NONZERO = Miz3_inline.prove
 (`!z. ~(cexp z = Cx(&0))`,
  ("@binding:Complex/complex_transc.ml:103:4:CEXP_NONZERO:0", {miz|!(z:complex). (~(cexp z = Cx (&0)))
proof
  let z be complex;
  ~(complex (cos (Im z),sin (Im z)) = Cx (&0)) [sufficient]
  proof
    ~(cos (Im z) = &0 /\ sin (Im z) = &0) [sufficient2] by (MP_TAC (SPEC (parse_term "Im z") SIN_CIRCLE) THEN CONV_TAC REAL_RING);
  qed by REWRITE_TAC [CX_DEF; RE; IM; COMPLEX_EQ], sufficient2;
qed by REWRITE_TAC [cexp; COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ], sufficient;
|miz}));;

let CEXP_NEG_LMUL = Miz3_inline.prove
 (`!z. cexp(--z) * cexp(z) = Cx(&1)`,
  ("@binding:Complex/complex_transc.ml:109:4:CEXP_NEG_LMUL:0", {miz|!(z:complex).
    (complex_mul:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_neg:complex->complex) (z:complex)))
    ((cexp:complex->complex) (z:complex)) =
    (Cx:real->complex) ((real_of_num:num->real)1) [1] by REWRITE_TAC [GSYM CEXP_ADD; COMPLEX_ADD_LINV; CEXP_0];
|miz}));;

let CEXP_NEG_RMUL = Miz3_inline.prove
 (`!z. cexp(z) * cexp(--z) = Cx(&1)`,
  ("@binding:Complex/complex_transc.ml:113:4:CEXP_NEG_RMUL:0", {miz|!(z:complex).
    (complex_mul:complex->complex->complex)
    ((cexp:complex->complex) (z:complex))
    ((cexp:complex->complex)
    ((complex_neg:complex->complex) (z:complex))) =
    (Cx:real->complex) ((real_of_num:num->real)1) [1] by REWRITE_TAC [GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0];
|miz}));;

let CEXP_NEG = Miz3_inline.prove
 (`!z. cexp(--z) = inv(cexp z)`,
  ("@binding:Complex/complex_transc.ml:117:4:CEXP_NEG:0", {miz|!(z:complex).
    (cexp:complex->complex)
    ((complex_neg:complex->complex) (z:complex)) =
    (complex_inv:complex->complex)
    ((cexp:complex->complex) (z:complex)) [1] by MESON_TAC [CEXP_NEG_LMUL; COMPLEX_MUL_LINV_UNIQ];
|miz}));;

let CEXP_SUB = Miz3_inline.prove
 (`!w z. cexp(w - z) = cexp(w) / cexp(z)`,
  ("@binding:Complex/complex_transc.ml:121:4:CEXP_SUB:0", {miz|!(w:complex) (z:complex).
    (cexp:complex->complex)
    ((complex_sub:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_div:complex->complex->complex)
    ((cexp:complex->complex) (w:complex))
    ((cexp:complex->complex) (z:complex)) [1] by REWRITE_TAC [complex_sub; complex_div; CEXP_NEG; CEXP_ADD];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex trig functions.                                                   *)
(* ------------------------------------------------------------------------- *)

let ccos = new_definition
  `ccos z = (cexp(ii * z) + cexp(--ii * z)) / Cx(&2)`;;

let csin = new_definition
  `csin z = (cexp(ii * z) - cexp(--ii * z)) / (Cx(&2) * ii)`;;

let CX_CSIN,CX_CCOS = ((Miz3_inline.theorem "@binding:Complex/complex_transc.ml:135:4:CX_CSIN:0" {miz|!(x:real).
    (Cx:real->complex) ((sin:real->real) (x:real)) =
    (csin:complex->complex) ((Cx:real->complex) (x:real)) [1]
proof
  !(x:real).
      (complex:real#real->complex)
      ((sin:real->real) (x:real),(real_of_num:num->real)0) =
      (complex:real#real->complex)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((sin:real->real) (x:real)))
       ((real_div:real->real->real)
        ((real_neg:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1)))
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1))
       2)))),
       (real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((sin:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1))
       2)))) [2]
  proof
    let x be real;
    (sin:real->real) (x:real) =
    (real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2))) [3] by CONV_TAC REAL_RING;
    ((,):real->real->real#real) ((sin:real->real) (x:real)) =
    ((,):real->real->real#real)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
    (sin:real->real) (x:real),(real_of_num:num->real)0 =
    (real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2))),
    (real_of_num:num->real)0 [5]
      by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),4;
    (complex:real#real->complex)
    ((sin:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((sin:real->real) (x:real)))
     ((real_div:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))),
     (real_of_num:num->real)0) [6]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),5;
    (complex:real#real->complex)
    ((sin:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((sin:real->real) (x:real)))
     ((real_div:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))),
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
     ((real_of_num:num->real)0)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO]),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7;
  !(x:real).
      (complex:real#real->complex)
      ((cos:real->real) (x:real),(real_of_num:num->real)0) =
      (complex:real#real->complex)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((cos:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))),
       (real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((cos:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)))) [8]
  proof
    let x be real;
    (cos:real->real) (x:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [9] from CONV_TAC REAL_RING;
    ((,):real->real->real#real) ((cos:real->real) (x:real)) =
    ((,):real->real->real#real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),9;
    (cos:real->real) (x:real),(real_of_num:num->real)0 =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)),
    (real_of_num:num->real)0 [11]
      by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),10;
    (complex:real#real->complex)
    ((cos:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)),
     (real_of_num:num->real)0) [12]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),11;
    (complex:real#real->complex)
    ((cos:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)),
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_of_num:num->real)0)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO]),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),13;
  (!(x:real).
       (complex:real#real->complex)
       ((sin:real->real) (x:real),(real_of_num:num->real)0) =
       (complex:real#real->complex)
       ((real_sub:real->real->real) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((sin:real->real) (x:real)))
        ((real_div:real->real->real)
         ((real_neg:real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1))
        2)))),
        (real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((sin:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1))
        2))))) /\
  (!(x:real).
       (complex:real#real->complex)
       ((cos:real->real) (x:real),(real_of_num:num->real)0) =
       (complex:real#real->complex)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((cos:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))),
        (real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((cos:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,8;
  (!(x:real).
       (Cx:real->complex) ((sin:real->real) (x:real)) =
       (csin:complex->complex) ((Cx:real->complex) (x:real))) /\
  (!(x:real).
       (Cx:real->complex) ((cos:real->real) (x:real)) =
       (ccos:complex->complex) ((Cx:real->complex) (x:real))) [15] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [csin;
  ccos;
  cexp;
  CX_DEF;
  ii;
  RE;
  IM;
  complex_mul;
  complex_add;
  REAL_MUL_RZERO;
  REAL_MUL_LZERO;
  REAL_SUB_RZERO;
  REAL_MUL_LID;
  complex_neg;
  REAL_EXP_0;
  REAL_ADD_LID;
  REAL_MUL_LNEG;
  REAL_NEG_0;
  REAL_ADD_RID;
  complex_sub;
  SIN_NEG;
  COS_NEG;
  GSYM REAL_MUL_2;
  GSYM real_sub;
  complex_div;
  REAL_SUB_REFL;
  complex_inv;
  REAL_SUB_RNEG]),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!x. Cx(sin x) = csin(Cx x)) /\\ (!x. Cx(cos x) = ccos(Cx x))") (ACCEPT_TAC o CONJUNCT1)),15;
|miz}),(Miz3_inline.theorem "@binding:Complex/complex_transc.ml:135:12:CX_CCOS:0" {miz|!(x:real).
    (Cx:real->complex) ((cos:real->real) (x:real)) =
    (ccos:complex->complex) ((Cx:real->complex) (x:real)) [1]
proof
  !(x:real).
      (complex:real#real->complex)
      ((sin:real->real) (x:real),(real_of_num:num->real)0) =
      (complex:real#real->complex)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((sin:real->real) (x:real)))
       ((real_div:real->real->real)
        ((real_neg:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1)))
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1))
       2)))),
       (real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((sin:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
       ((real_pow:real->num->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1))
       2)))) [2]
  proof
    let x be real;
    (sin:real->real) (x:real) =
    (real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2))) [3] by CONV_TAC REAL_RING;
    ((,):real->real->real#real) ((sin:real->real) (x:real)) =
    ((,):real->real->real#real)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2)))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
    (sin:real->real) (x:real),(real_of_num:num->real)0 =
    (real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
    ((real_div:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_of_num:num->real)2))),
    (real_of_num:num->real)0 [5]
      by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),4;
    (complex:real#real->complex)
    ((sin:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((sin:real->real) (x:real)))
     ((real_div:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))),
     (real_of_num:num->real)0) [6]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),5;
    (complex:real#real->complex)
    ((sin:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((sin:real->real) (x:real)))
     ((real_div:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))),
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((sin:real->real) (x:real)))
     ((real_of_num:num->real)0)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO]),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),7;
  !(x:real).
      (complex:real#real->complex)
      ((cos:real->real) (x:real),(real_of_num:num->real)0) =
      (complex:real#real->complex)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((cos:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))),
       (real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((cos:real->real) (x:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)0)
       ((real_add:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)))) [8]
  proof
    let x be real;
    (cos:real->real) (x:real) =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [9] from CONV_TAC REAL_RING;
    ((,):real->real->real#real) ((cos:real->real) (x:real)) =
    ((,):real->real->real#real)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),9;
    (cos:real->real) (x:real),(real_of_num:num->real)0 =
    (real_mul:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((cos:real->real) (x:real)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)),
    (real_of_num:num->real)0 [11]
      by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),10;
    (complex:real#real->complex)
    ((cos:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)),
     (real_of_num:num->real)0) [12]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),11;
    (complex:real#real->complex)
    ((cos:real->real) (x:real),(real_of_num:num->real)0) =
    (complex:real#real->complex)
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2)),
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((cos:real->real) (x:real)))
     ((real_of_num:num->real)0)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RZERO]),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),13;
  (!(x:real).
       (complex:real#real->complex)
       ((sin:real->real) (x:real),(real_of_num:num->real)0) =
       (complex:real#real->complex)
       ((real_sub:real->real->real) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((sin:real->real) (x:real)))
        ((real_div:real->real->real)
         ((real_neg:real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1)))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1))
        2)))),
        (real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((sin:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
        ((real_pow:real->num->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_of_num:num->real)1))
        2))))) /\
  (!(x:real).
       (complex:real#real->complex)
       ((cos:real->real) (x:real),(real_of_num:num->real)0) =
       (complex:real#real->complex)
       ((real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((cos:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))),
        (real_mul:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((cos:real->real) (x:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2) 2)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) 2))))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,8;
  (!(x:real).
       (Cx:real->complex) ((sin:real->real) (x:real)) =
       (csin:complex->complex) ((Cx:real->complex) (x:real))) /\
  (!(x:real).
       (Cx:real->complex) ((cos:real->real) (x:real)) =
       (ccos:complex->complex) ((Cx:real->complex) (x:real))) [15] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [csin;
  ccos;
  cexp;
  CX_DEF;
  ii;
  RE;
  IM;
  complex_mul;
  complex_add;
  REAL_MUL_RZERO;
  REAL_MUL_LZERO;
  REAL_SUB_RZERO;
  REAL_MUL_LID;
  complex_neg;
  REAL_EXP_0;
  REAL_ADD_LID;
  REAL_MUL_LNEG;
  REAL_NEG_0;
  REAL_ADD_RID;
  complex_sub;
  SIN_NEG;
  COS_NEG;
  GSYM REAL_MUL_2;
  GSYM real_sub;
  complex_div;
  REAL_SUB_REFL;
  complex_inv;
  REAL_SUB_RNEG]),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "(!x. Cx(sin x) = csin(Cx x)) /\\ (!x. Cx(cos x) = ccos(Cx x))") (ACCEPT_TAC o CONJUNCT2)),15;
|miz}));;

let CSIN_0 = Miz3_inline.prove
 (`csin(Cx(&0)) = Cx(&0)`,
  ("@binding:Complex/complex_transc.ml:147:4:CSIN_0:0", {miz|csin (Cx (&0)) = Cx (&0) by REWRITE_TAC [GSYM CX_CSIN; SIN_0];
|miz}));;

let CCOS_0 = Miz3_inline.prove
 (`ccos(Cx(&0)) = Cx(&1)`,
  ("@binding:Complex/complex_transc.ml:151:4:CCOS_0:0", {miz|ccos (Cx (&0)) = Cx (&1) by REWRITE_TAC [GSYM CX_CCOS; COS_0];
|miz}));;

let CSIN_CIRCLE = Miz3_inline.prove
 (`!z. csin(z) pow 2 + ccos(z) pow 2 = Cx(&1)`,
  ("@binding:Complex/complex_transc.ml:155:4:CSIN_CIRCLE:0", {miz|!(z:complex).
    (complex_add:complex->complex->complex)
    ((complex_pow:complex->num->complex)
     ((csin:complex->complex) (z:complex))
    2)
    ((complex_pow:complex->num->complex)
     ((ccos:complex->complex) (z:complex))
    2) =
    (Cx:real->complex) ((real_of_num:num->real)1) [1]
proof
  let z be complex;
  (complex_pow:complex->num->complex) (ii:complex) 2 =
  (complex_neg:complex->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  ==> (complex_mul:complex->complex->complex)
      ((cexp:complex->complex)
      ((complex_neg:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))) =
      (Cx:real->complex) ((real_of_num:num->real)1)
  ==> (complex_add:complex->complex->complex)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_sub:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_neg:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))))
       ((complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)2))
       (ii:complex)))
      2)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_neg:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))))
       ((Cx:real->complex) ((real_of_num:num->real)2)))
      2) =
      (Cx:real->complex) ((real_of_num:num->real)1) [2]
    by CONV_TAC COMPLEX_FIELD;
  (complex_pow:complex->num->complex) (ii:complex) 2 =
  (complex_neg:complex->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  ==> (complex_mul:complex->complex->complex)
      ((cexp:complex->complex)
      ((complex_neg:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))) =
      (Cx:real->complex) ((real_of_num:num->real)1)
  ==> (complex_add:complex->complex->complex)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_sub:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (z:complex))))
       ((complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)2))
       (ii:complex)))
      2)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (z:complex))))
       ((Cx:real->complex) ((real_of_num:num->real)2)))
      2) =
      (Cx:real->complex) ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_MUL_LNEG]),2;
  (complex_mul:complex->complex->complex)
  ((cexp:complex->complex)
  ((complex_neg:complex->complex)
  ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
  ((cexp:complex->complex)
  ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))) =
  (Cx:real->complex) ((real_of_num:num->real)1)
  ==> (complex_add:complex->complex->complex)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_sub:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (z:complex))))
       ((complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)2))
       (ii:complex)))
      2)
      ((complex_pow:complex->num->complex)
       ((complex_div:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (z:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (z:complex))))
       ((Cx:real->complex) ((real_of_num:num->real)2)))
      2) =
      (Cx:real->complex) ((real_of_num:num->real)1) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),3;
  (complex_add:complex->complex->complex)
  ((complex_pow:complex->num->complex)
   ((complex_div:complex->complex->complex)
    ((complex_sub:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (z:complex))))
   ((complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
   (ii:complex)))
  2)
  ((complex_pow:complex->num->complex)
   ((complex_div:complex->complex->complex)
    ((complex_add:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (z:complex))))
   ((Cx:real->complex) ((real_of_num:num->real)2)))
  2) =
  (Cx:real->complex) ((real_of_num:num->real)1) [5] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPEC
     (parse_term
        "(complex_mul:complex->complex->complex) (ii:complex) (z:complex)")
     CEXP_NEG_LMUL)),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [csin; ccos]),5;
|miz}));;

let CSIN_ADD = Miz3_inline.prove
 (`!w z. csin(w + z) = csin(w) * ccos(z) + ccos(w) * csin(z)`,
  ("@binding:Complex/complex_transc.ml:162:4:CSIN_ADD:0", {miz|!(w:complex) (z:complex).
    (csin:complex->complex)
    ((complex_add:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_add:complex->complex->complex)
    ((complex_mul:complex->complex->complex)
     ((csin:complex->complex) (w:complex))
    ((ccos:complex->complex) (z:complex)))
    ((complex_mul:complex->complex->complex)
     ((ccos:complex->complex) (w:complex))
    ((csin:complex->complex) (z:complex))) [1]
proof
  let w z be complex;
  (complex_pow:complex->num->complex) (ii:complex) 2 =
  (complex_neg:complex->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  ==> (complex_div:complex->complex->complex)
      ((complex_sub:complex->complex->complex)
       ((complex_mul:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (w:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (w:complex)))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex)
       ((complex_neg:complex->complex) (ii:complex))
      (z:complex)))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex)) =
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((complex_sub:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (w:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (w:complex))))
       ((complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)2))
       (ii:complex)))
      ((complex_div:complex->complex->complex)
       ((complex_add:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((Cx:real->complex) ((real_of_num:num->real)2))))
      ((complex_mul:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (w:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (w:complex))))
       ((Cx:real->complex) ((real_of_num:num->real)2)))
      ((complex_div:complex->complex->complex)
       ((complex_sub:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex)))) [2] by CONV_TAC COMPLEX_FIELD;
  (complex_div:complex->complex->complex)
  ((complex_sub:complex->complex->complex)
   ((complex_mul:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
  ((complex_mul:complex->complex->complex)
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (w:complex)))
  ((cexp:complex->complex)
  ((complex_mul:complex->complex->complex)
   ((complex_neg:complex->complex) (ii:complex))
  (z:complex)))))
  ((complex_mul:complex->complex->complex)
   ((Cx:real->complex) ((real_of_num:num->real)2))
  (ii:complex)) =
  (complex_add:complex->complex->complex)
  ((complex_mul:complex->complex->complex)
   ((complex_div:complex->complex->complex)
    ((complex_sub:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (w:complex))))
   ((complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
   (ii:complex)))
  ((complex_div:complex->complex->complex)
   ((complex_add:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (z:complex))))
  ((Cx:real->complex) ((real_of_num:num->real)2))))
  ((complex_mul:complex->complex->complex)
   ((complex_div:complex->complex->complex)
    ((complex_add:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (w:complex))))
   ((Cx:real->complex) ((real_of_num:num->real)2)))
  ((complex_div:complex->complex->complex)
   ((complex_sub:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (z:complex))))
  ((complex_mul:complex->complex->complex)
   ((Cx:real->complex) ((real_of_num:num->real)2))
  (ii:complex)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [csin; ccos; COMPLEX_ADD_LDISTRIB; CEXP_ADD]),3;
|miz}));;

let CCOS_ADD = Miz3_inline.prove
 (`!w z. ccos(w + z) = ccos(w) * ccos(z) - csin(w) * csin(z)`,
  ("@binding:Complex/complex_transc.ml:168:4:CCOS_ADD:0", {miz|!(w:complex) (z:complex).
    (ccos:complex->complex)
    ((complex_add:complex->complex->complex) (w:complex) (z:complex)) =
    (complex_sub:complex->complex->complex)
    ((complex_mul:complex->complex->complex)
     ((ccos:complex->complex) (w:complex))
    ((ccos:complex->complex) (z:complex)))
    ((complex_mul:complex->complex->complex)
     ((csin:complex->complex) (w:complex))
    ((csin:complex->complex) (z:complex))) [1]
proof
  let w z be complex;
  (complex_pow:complex->num->complex) (ii:complex) 2 =
  (complex_neg:complex->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  ==> (complex_div:complex->complex->complex)
      ((complex_add:complex->complex->complex)
       ((complex_mul:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (w:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (w:complex)))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex)
       ((complex_neg:complex->complex) (ii:complex))
      (z:complex)))))
      ((Cx:real->complex) ((real_of_num:num->real)2)) =
      (complex_sub:complex->complex->complex)
      ((complex_mul:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((complex_add:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (w:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (w:complex))))
       ((Cx:real->complex) ((real_of_num:num->real)2)))
      ((complex_div:complex->complex->complex)
       ((complex_add:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((Cx:real->complex) ((real_of_num:num->real)2))))
      ((complex_mul:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((complex_sub:complex->complex->complex)
         ((cexp:complex->complex)
         ((complex_mul:complex->complex->complex) (ii:complex)
         (w:complex)))
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex)
         ((complex_neg:complex->complex) (ii:complex))
        (w:complex))))
       ((complex_mul:complex->complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)2))
       (ii:complex)))
      ((complex_div:complex->complex->complex)
       ((complex_sub:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex)))) [2] by CONV_TAC COMPLEX_FIELD;
  (complex_div:complex->complex->complex)
  ((complex_add:complex->complex->complex)
   ((complex_mul:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
  ((complex_mul:complex->complex->complex)
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (w:complex)))
  ((cexp:complex->complex)
  ((complex_mul:complex->complex->complex)
   ((complex_neg:complex->complex) (ii:complex))
  (z:complex)))))
  ((Cx:real->complex) ((real_of_num:num->real)2)) =
  (complex_sub:complex->complex->complex)
  ((complex_mul:complex->complex->complex)
   ((complex_div:complex->complex->complex)
    ((complex_add:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (w:complex))))
   ((Cx:real->complex) ((real_of_num:num->real)2)))
  ((complex_div:complex->complex->complex)
   ((complex_add:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (z:complex))))
  ((Cx:real->complex) ((real_of_num:num->real)2))))
  ((complex_mul:complex->complex->complex)
   ((complex_div:complex->complex->complex)
    ((complex_sub:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (w:complex)))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((complex_neg:complex->complex) (ii:complex))
    (w:complex))))
   ((complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
   (ii:complex)))
  ((complex_div:complex->complex->complex)
   ((complex_sub:complex->complex->complex)
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
   ((cexp:complex->complex)
   ((complex_mul:complex->complex->complex)
    ((complex_neg:complex->complex) (ii:complex))
   (z:complex))))
  ((complex_mul:complex->complex->complex)
   ((Cx:real->complex) ((real_of_num:num->real)2))
  (ii:complex)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [csin; ccos; COMPLEX_ADD_LDISTRIB; CEXP_ADD]),3;
|miz}));;

let CSIN_NEG = Miz3_inline.prove
 (`!z. csin(--z) = --(csin(z))`,
  ("@binding:Complex/complex_transc.ml:174:4:CSIN_NEG:0", {miz|!(z:complex).
    (csin:complex->complex)
    ((complex_neg:complex->complex) (z:complex)) =
    (complex_neg:complex->complex)
    ((csin:complex->complex) (z:complex)) [1]
proof
  !(z:complex).
      (complex_div:complex->complex->complex)
      ((complex_sub:complex->complex->complex)
       ((cexp:complex->complex)
       ((complex_neg:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex))))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex)) =
      (complex_neg:complex->complex)
      ((complex_div:complex->complex->complex)
       ((complex_sub:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_neg:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex)))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex))) [2]
  proof
    let z be complex;
    (complex_pow:complex->num->complex) (ii:complex) 2 =
    (complex_neg:complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
    ==> (complex_div:complex->complex->complex)
    ((complex_sub:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_neg:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)2))
    (ii:complex)) =
    (complex_neg:complex->complex)
    ((complex_div:complex->complex->complex)
     ((complex_sub:complex->complex->complex)
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex)))
     ((cexp:complex->complex)
     ((complex_neg:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))))
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)2))
    (ii:complex))) [3] by CONV_TAC COMPLEX_FIELD;
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [csin; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG]),2;
|miz}));;

let CCOS_NEG = Miz3_inline.prove
 (`!z. ccos(--z) = ccos(z)`,
  ("@binding:Complex/complex_transc.ml:180:4:CCOS_NEG:0", {miz|!(z:complex).
    (ccos:complex->complex)
    ((complex_neg:complex->complex) (z:complex)) =
    (ccos:complex->complex) (z:complex) [1]
proof
  !(z:complex).
      (complex_div:complex->complex->complex)
      ((complex_add:complex->complex->complex)
       ((cexp:complex->complex)
       ((complex_neg:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex))))
      ((cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))))
      ((Cx:real->complex) ((real_of_num:num->real)2)) =
      (complex_div:complex->complex->complex)
      ((complex_add:complex->complex->complex)
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex) (ii:complex)
       (z:complex)))
      ((cexp:complex->complex)
      ((complex_neg:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex)))))
      ((Cx:real->complex) ((real_of_num:num->real)2)) [2]
  proof
    let z be complex;
    (complex_pow:complex->num->complex) (ii:complex) 2 =
    (complex_neg:complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)1))
    ==> (complex_div:complex->complex->complex)
    ((complex_add:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_neg:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
    ((cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex))))
    ((Cx:real->complex) ((real_of_num:num->real)2)) =
    (complex_div:complex->complex->complex)
    ((complex_add:complex->complex->complex)
     ((cexp:complex->complex)
     ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))
    ((cexp:complex->complex)
    ((complex_neg:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)))))
    ((Cx:real->complex) ((real_of_num:num->real)2)) [3]
      by CONV_TAC COMPLEX_FIELD;
  qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ccos; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG]),2;
|miz}));;

let CSIN_DOUBLE = Miz3_inline.prove
 (`!z. csin(Cx(&2) * z) = Cx(&2) * csin(z) * ccos(z)`,
  ("@binding:Complex/complex_transc.ml:186:4:CSIN_DOUBLE:0", {miz|!(z:complex).
    (csin:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)2))
    (z:complex)) =
    (complex_mul:complex->complex->complex)
    ((Cx:real->complex) ((real_of_num:num->real)2))
    ((complex_mul:complex->complex->complex)
     ((csin:complex->complex) (z:complex))
    ((ccos:complex->complex) (z:complex))) [1]
proof
  !(z:complex).
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex)
       ((csin:complex->complex) (z:complex))
      ((ccos:complex->complex) (z:complex)))
      ((complex_mul:complex->complex->complex)
       ((ccos:complex->complex) (z:complex))
      ((csin:complex->complex) (z:complex))) =
      (complex_add:complex->complex->complex)
      ((complex_mul:complex->complex->complex)
       ((csin:complex->complex) (z:complex))
      ((ccos:complex->complex) (z:complex)))
      ((complex_mul:complex->complex->complex)
       ((csin:complex->complex) (z:complex))
      ((ccos:complex->complex) (z:complex))) [2]
    by CONV_TAC COMPLEX_RING;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [COMPLEX_RING
     (parse_term
        "(complex_mul:complex->complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)2))\n(x:complex) =\n(complex_add:complex->complex->complex) (x:complex) (x:complex)");
  CSIN_ADD]),2;
|miz}));;

let CCOS_DOUBLE = Miz3_inline.prove
 (`!z. ccos(Cx(&2) * z) = (ccos(z) pow 2) - (csin(z) pow 2)`,
  ("@binding:Complex/complex_transc.ml:191:4:CCOS_DOUBLE:0", {miz|!(z:complex).
    (ccos:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)2))
    (z:complex)) =
    (complex_sub:complex->complex->complex)
    ((complex_pow:complex->num->complex)
     ((ccos:complex->complex) (z:complex))
    2)
    ((complex_pow:complex->num->complex)
     ((csin:complex->complex) (z:complex))
    2) [1]
proof
  !(z:complex).
      (complex_sub:complex->complex->complex)
      ((complex_mul:complex->complex->complex)
       ((ccos:complex->complex) (z:complex))
      ((ccos:complex->complex) (z:complex)))
      ((complex_mul:complex->complex->complex)
       ((csin:complex->complex) (z:complex))
      ((csin:complex->complex) (z:complex))) =
      (complex_sub:complex->complex->complex)
      ((complex_pow:complex->num->complex)
       ((ccos:complex->complex) (z:complex))
      2)
      ((complex_pow:complex->num->complex)
       ((csin:complex->complex) (z:complex))
      2) [2] by CONV_TAC COMPLEX_RING;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [COMPLEX_RING
     (parse_term
        "(complex_mul:complex->complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)2))\n(x:complex) =\n(complex_add:complex->complex->complex) (x:complex) (x:complex)");
  CCOS_ADD]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler and de Moivre formulas.                                             *)
(* ------------------------------------------------------------------------- *)

let CEXP_EULER = Miz3_inline.prove
 (`!z. cexp(ii * z) = ccos(z) + ii * csin(z)`,
  ("@binding:Complex/complex_transc.ml:200:4:CEXP_EULER:0", {miz|!(z:complex).
    (cexp:complex->complex)
    ((complex_mul:complex->complex->complex) (ii:complex) (z:complex)) =
    (complex_add:complex->complex->complex)
    ((ccos:complex->complex) (z:complex))
    ((complex_mul:complex->complex->complex) (ii:complex)
    ((csin:complex->complex) (z:complex))) [1]
proof
  (complex_pow:complex->num->complex) (ii:complex) 2 =
  (complex_neg:complex->complex)
  ((Cx:real->complex) ((real_of_num:num->real)1))
  ==> (!(z:complex).
           (cexp:complex->complex)
           ((complex_mul:complex->complex->complex) (ii:complex)
           (z:complex)) =
           (complex_add:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((complex_add:complex->complex->complex)
             ((cexp:complex->complex)
             ((complex_mul:complex->complex->complex) (ii:complex)
             (z:complex)))
            ((cexp:complex->complex)
            ((complex_mul:complex->complex->complex)
             ((complex_neg:complex->complex) (ii:complex))
            (z:complex))))
           ((Cx:real->complex) ((real_of_num:num->real)2)))
           ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_div:complex->complex->complex)
            ((complex_sub:complex->complex->complex)
             ((cexp:complex->complex)
             ((complex_mul:complex->complex->complex) (ii:complex)
             (z:complex)))
            ((cexp:complex->complex)
            ((complex_mul:complex->complex->complex)
             ((complex_neg:complex->complex) (ii:complex))
            (z:complex))))
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)2))
           (ii:complex))))) [2] by CONV_TAC COMPLEX_FIELD;
  !(z:complex).
      (cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex)) =
      (complex_add:complex->complex->complex)
      ((complex_div:complex->complex->complex)
       ((complex_add:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((Cx:real->complex) ((real_of_num:num->real)2)))
      ((complex_mul:complex->complex->complex) (ii:complex)
      ((complex_div:complex->complex->complex)
       ((complex_sub:complex->complex->complex)
        ((cexp:complex->complex)
        ((complex_mul:complex->complex->complex) (ii:complex)
        (z:complex)))
       ((cexp:complex->complex)
       ((complex_mul:complex->complex->complex)
        ((complex_neg:complex->complex) (ii:complex))
       (z:complex))))
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)2))
      (ii:complex)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC COMPLEX_POW_II_2),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ccos; csin]),3;
|miz}));;

let DEMOIVRE = Miz3_inline.prove
 (`!z n. (ccos z + ii * csin z) pow n =
         ccos(Cx(&n) * z) + ii * csin(Cx(&n) * z)`,
  ("@binding:Complex/complex_transc.ml:205:4:DEMOIVRE:0", {miz|!(z:complex) (n:num).
    (complex_pow:complex->num->complex)
    ((complex_add:complex->complex->complex)
     ((ccos:complex->complex) (z:complex))
    ((complex_mul:complex->complex->complex) (ii:complex)
    ((csin:complex->complex) (z:complex))))
    (n:num) =
    (complex_add:complex->complex->complex)
    ((ccos:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
    (z:complex)))
    ((complex_mul:complex->complex->complex) (ii:complex)
    ((csin:complex->complex)
    ((complex_mul:complex->complex->complex)
     ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
    (z:complex)))) [1]
proof
  !(z:complex) (n:num).
      (cexp:complex->complex)
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
      ((complex_mul:complex->complex->complex) (ii:complex)
      (z:complex))) =
      (cexp:complex->complex)
      ((complex_mul:complex->complex->complex) (ii:complex)
      ((complex_mul:complex->complex->complex)
       ((Cx:real->complex) ((real_of_num:num->real)(n:num)))
      (z:complex))) [2] by REWRITE_TAC [COMPLEX_MUL_AC];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CEXP_EULER; GSYM CEXP_MUL]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COMPLEX = Miz3_inline.prove
 (`!P. (?z. P (Re z) (Im z)) <=> ?x y. P x y`,
  ("@binding:Complex/complex_transc.ml:215:4:EXISTS_COMPLEX:0", {miz|!(P:real->real->bool). ((exists z. P (Re z) (Im z)) <=> (exists x y. P x y)) by MESON_TAC [RE; IM; COMPLEX];
|miz}));;

let COMPLEX_UNIMODULAR_POLAR = Miz3_inline.prove
 (`!z. (norm z = &1) ==> ?x. z = complex(cos(x),sin(x))`,
  ("@binding:Complex/complex_transc.ml:219:4:COMPLEX_UNIMODULAR_POLAR:0", {miz|!(z:complex).
    (complex_norm:complex->real) (z:complex) = (real_of_num:num->real)1
    ==> (?(x:real).
             (z:complex) =
             (complex:real#real->complex)
             ((cos:real->real) (x:real),(sin:real->real) (x:real))) [1]
proof
  let z be complex;
  !(t:real).
      (Re:complex->real) (z:complex) = (cos:real->real) (t:real) /\
      (Im:complex->real) (z:complex) = (sin:real->real) (t:real)
      ==> (?(x:real).
               (z:complex) =
               (complex:real#real->complex)
               ((cos:real->real) (x:real),(sin:real->real) (x:real))) [2]
  proof
    let t be real;
    assume (Re:complex->real) (z:complex) = (cos:real->real) (t:real) /\
           (Im:complex->real) (z:complex) = (sin:real->real) (t:real) [3];
    (z:complex) =
    (complex:real#real->complex)
    ((cos:real->real) (t:real),(sin:real->real) (t:real)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_EQ; RE; IM]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "t:real")),3,4;
  (real_add:real->real->real)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2) =
  (real_of_num:num->real)1
  ==> (?(x:real).
           (z:complex) =
           (complex:real#real->complex)
           ((cos:real->real) (x:real),(sin:real->real) (x:real))) [5] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "t:real")) (MATCH_MP CIRCLE_SINCOS))),2;
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
  ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))) =
  (real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)1)
  ==> (?(x:real).
           (z:complex) =
           (complex:real#real->complex)
           ((cos:real->real) (x:real),(sin:real->real) (x:real))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_POW_2; REAL_MUL_LID]),5;
  (real_pow:real->num->real)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2)))
  2 =
  (real_pow:real->num->real) ((real_of_num:num->real)1) 2
  ==> (?(x:real).
           (z:complex) =
           (complex:real#real->complex)
           ((cos:real->real) (x:real),(sin:real->real) (x:real))) [7] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_POW_2;
  REWRITE_RULE [REAL_POW_2] SQRT_POW_2;
  REAL_LE_SQUARE;
  REAL_LE_ADD]),6;
  (real_pow:real->num->real) ((complex_norm:complex->real) (z:complex))
  2 =
  (real_pow:real->num->real) ((real_of_num:num->real)1) 2
  ==> (?(x:real).
           (z:complex) =
           (complex:real#real->complex)
           ((cos:real->real) (x:real),(sin:real->real) (x:real))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (C AP_THM (parse_term "2")))
     (AP_TERM (parse_term "(pow):real->num->real")))),8;
|miz}));;

let SIN_INTEGER_2PI = Miz3_inline.prove
 (`!n. integer n ==> sin((&2 * pi) * n) = &0`,
  ("@binding:Complex/complex_transc.ml:230:4:SIN_INTEGER_2PI:0", {miz|!(n:real). (integer n ==> sin ((&2 * pi) * n) = &0)
proof
  forall n.
      (exists n'. n = &n' \/ n = -- &n') ==> sin ((&2 * pi) * n) = &0 [sufficient]
  proof
    now [first]
      let n' be num;
      let n be real;
      assume n = &n' [hyp];
      thus sin ((&2 * pi) * n) = &0
      proof
        sin ((&2 * pi) * &n') = &0 [sufficient2]
        proof
          &2 * sin (pi * &n') * cos (pi * &n') = &0 [sufficient3] by (REWRITE_TAC [REAL_ARITH (parse_term "pi * &n = &n * pi"); SIN_NPI] THEN REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0]), hyp;
        qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; SIN_DOUBLE], sufficient3;
      qed by ASM_REWRITE_TAC [REAL_MUL_RNEG; SIN_NEG], hyp, sufficient2;
    end;
    now [second]
      let n' be num;
      let n be real;
      assume n = -- &n' [hyp2];
      thus sin ((&2 * pi) * n) = &0
      proof
        --sin ((&2 * pi) * &n') = &0 [sufficient4]
        proof
          --(&2 * sin (pi * &n') * cos (pi * &n')) = &0 [sufficient5] by (REWRITE_TAC [REAL_ARITH (parse_term "pi * &n = &n * pi"); SIN_NPI] THEN REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0]), hyp2;
        qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; SIN_DOUBLE], sufficient5;
      qed by ASM_REWRITE_TAC [REAL_MUL_RNEG; SIN_NEG], hyp2, sufficient4;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC
  [integer; REAL_ARITH (parse_term "abs(x) = &n <=> x = &n \\/ x = -- &n")], sufficient;
|miz}));;

let COS_INTEGER_2PI = Miz3_inline.prove
 (`!n. integer n ==> cos((&2 * pi) * n) = &1`,
  ("@binding:Complex/complex_transc.ml:238:4:COS_INTEGER_2PI:0", {miz|!(n:real). (integer n ==> cos ((&2 * pi) * n) = &1)
proof
  forall n.
      (exists n'. n = &n' \/ n = -- &n') ==> cos ((&2 * pi) * n) = &1 [sufficient]
  proof
    now [first]
      let n' be num;
      let n be real;
      assume n = &n' [hyp];
      thus cos ((&2 * pi) * n) = &1
      proof
        cos ((&2 * pi) * &n') = &1 [sufficient2]
        proof
          cos (pi * &n') pow 2 - sin (pi * &n') pow 2 = &1 [sufficient3]
          proof
            -- &1 pow n' pow 2 - &0 pow 2 = &1 [sufficient4]
            proof
              -- &1 pow (n' * 2) - &0 pow 2 = &1 [sufficient5]
              proof
                -- &1 pow (2 * n') - &0 pow 2 = &1 [sufficient6]
                proof
                  (-- &1 * -- &1) pow n' - &0 * &0 = &1 [sufficient7] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_ONE; REAL_SUB_RZERO]), hyp;
                qed by REWRITE_TAC [GSYM REAL_POW_POW; REAL_POW_2], sufficient7;
              qed by ONCE_REWRITE_TAC [MULT_SYM], hyp, sufficient6;
            qed by REWRITE_TAC [REAL_POW_POW], sufficient5;
          qed by REWRITE_TAC [REAL_ARITH (parse_term "pi * &n = &n * pi"); SIN_NPI; COS_NPI], sufficient4;
        qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; COS_DOUBLE], sufficient3;
      qed by ASM_REWRITE_TAC [REAL_MUL_RNEG; COS_NEG], hyp, sufficient2;
    end;
    now [second]
      let n' be num;
      let n be real;
      assume n = -- &n' [hyp2];
      thus cos ((&2 * pi) * n) = &1
      proof
        cos ((&2 * pi) * &n') = &1 [sufficient8]
        proof
          cos (pi * &n') pow 2 - sin (pi * &n') pow 2 = &1 [sufficient9]
          proof
            -- &1 pow n' pow 2 - &0 pow 2 = &1 [sufficient10]
            proof
              -- &1 pow (n' * 2) - &0 pow 2 = &1 [sufficient11]
              proof
                -- &1 pow (2 * n') - &0 pow 2 = &1 [sufficient12]
                proof
                  (-- &1 * -- &1) pow n' - &0 * &0 = &1 [sufficient13] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_ONE; REAL_SUB_RZERO]), hyp2;
                qed by REWRITE_TAC [GSYM REAL_POW_POW; REAL_POW_2], sufficient13;
              qed by ONCE_REWRITE_TAC [MULT_SYM], hyp2, sufficient12;
            qed by REWRITE_TAC [REAL_POW_POW], sufficient11;
          qed by REWRITE_TAC [REAL_ARITH (parse_term "pi * &n = &n * pi"); SIN_NPI; COS_NPI], sufficient10;
        qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; COS_DOUBLE], sufficient9;
      qed by ASM_REWRITE_TAC [REAL_MUL_RNEG; COS_NEG], hyp2, sufficient8;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC
  [integer; REAL_ARITH (parse_term "abs(x) = &n <=> x = &n \\/ x = -- &n")], sufficient;
|miz}));;

let SINCOS_PRINCIPAL_VALUE = Miz3_inline.prove
 (`!x. ?y. (--pi < y /\ y <= pi) /\ (sin(y) = sin(x) /\ cos(y) = cos(x))`,
  ("@binding:Complex/complex_transc.ml:249:4:SINCOS_PRINCIPAL_VALUE:0", {miz|!(x:real). (exists y. (--pi < y /\ y <= pi) /\ sin y = sin x /\ cos y = cos x)
proof
  let x be real;
  take pi - (&2 * pi) * frac ((pi - x) / (&2 * pi));
  thus --pi < pi - (&2 * pi) * frac ((pi - x) / (&2 * pi)) /\
  pi - (&2 * pi) * frac ((pi - x) / (&2 * pi)) <= pi by SIMP_TAC
    [REAL_ARITH (parse_term "--p < p - x <=> x < (&2 * p) * &1");
    REAL_ARITH (parse_term "p - x <= p <=> (&2 * p) * &0 <= x");
    REAL_LT_LMUL_EQ;
    REAL_LE_LMUL_EQ;
    REAL_LT_MUL;
    PI_POS;
    REAL_OF_NUM_LT;
    ARITH;
    FLOOR_FRAC];
  thus sin (pi - (&2 * pi) * frac ((pi - x) / (&2 * pi))) = sin x /\
  cos (pi - (&2 * pi) * frac ((pi - x) / (&2 * pi))) = cos x
  proof
    sin
    (pi -
     ((&2 * pi) * (pi - x) / (&2 * pi) -
      (&2 * pi) * floor ((pi - x) / (&2 * pi)))) =
    sin x /\
    cos
    (pi -
     ((&2 * pi) * (pi - x) / (&2 * pi) -
      (&2 * pi) * floor ((pi - x) / (&2 * pi)))) =
    cos x [sufficient]
    proof
      sin x * cos ((&2 * pi) * floor ((pi - x) / (&2 * pi))) +
      cos x * sin ((&2 * pi) * floor ((pi - x) / (&2 * pi))) =
      sin x /\
      cos x * cos ((&2 * pi) * floor ((pi - x) / (&2 * pi))) -
      sin x * sin ((&2 * pi) * floor ((pi - x) / (&2 * pi))) =
      cos x [sufficient2] by (SIMP_TAC [FLOOR_FRAC; SIN_INTEGER_2PI; COS_INTEGER_2PI] THEN CONV_TAC REAL_RING);
    qed by SIMP_TAC
      [REAL_DIV_LMUL;
      REAL_ENTIRE;
      REAL_OF_NUM_EQ;
      ARITH;
      REAL_LT_IMP_NZ;
      PI_POS;
      REAL_ARITH (parse_term "a - (a - b - c):real = b + c");
      SIN_ADD;
      COS_ADD], sufficient2;
  qed by REWRITE_TAC [FRAC_FLOOR; REAL_SUB_LDISTRIB], sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Complex logarithms (the conventional principal value).                    *)
(* ------------------------------------------------------------------------- *)

let clog = new_definition
 `clog z = @w. cexp(w) = z /\ --pi < Im(w) /\ Im(w) <= pi`;;

let CLOG_WORKS = Miz3_inline.prove
 (`!z. ~(z = Cx(&0))
       ==> cexp(clog z) = z /\ --pi < Im(clog z) /\ Im(clog z) <= pi`,
  ("@binding:Complex/complex_transc.ml:270:4:CLOG_WORKS:0", {miz|!(z:complex). (~(z = Cx (&0))
==> cexp (clog z) = z /\ --pi < Im (clog z) /\ Im (clog z) <= pi)
proof
  let z be complex;
  assume ~(z = Cx (&0)) [hyp];
  cexp (@w. cexp w = z /\ --pi < Im w /\ Im w <= pi) = z /\
  --pi < Im (@w. cexp w = z /\ --pi < Im w /\ Im w <= pi) /\
  Im (@w. cexp w = z /\ --pi < Im w /\ Im w <= pi) <= pi [sufficient]
  proof
    exists w. cexp w = z /\ --pi < Im w /\ Im w <= pi [sufficient2]
    proof
      exists x y.
          Cx (exp x) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi [sufficient3]
      proof
        take ln (norm z);
        exp (ln (norm z)) = norm z [first] by ASM_MESON_TAC [REAL_EXP_LN; COMPLEX_NORM_NZ], hyp;
        exists y.
            Cx (norm z) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi [second]
        proof
          (norm (z / Cx (norm z)) = &1
           ==> (exists x. z / Cx (norm z) = complex (cos x,sin x)))
          ==> (exists y.
                   Cx (norm z) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi) [sufficient4]
          proof
            norm (z / Cx (norm z)) = &1 [first2] by (ASM_SIMP_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN ASM_SIMP_TAC [COMPLEX_ABS_NORM; REAL_DIV_REFL; COMPLEX_NORM_ZERO]), hyp;
            (exists x. z / Cx (norm z) = complex (cos x,sin x))
            ==> (exists y.
                     Cx (norm z) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi) [second2]
            proof
              assume exists x. z / Cx (norm z) = complex (cos x,sin x) [given];
              consider x such that z / Cx (norm z) = complex (cos x,sin x) [given_fact] by MESON_TAC, given;
              (exists y. (--pi < y /\ y <= pi) /\ sin y = sin x /\ cos y = cos x)
              ==> (exists y.
                       Cx (norm z) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi) [sufficient5]
              proof
                forall y.
                    (--pi < y /\ y <= pi) /\ sin y = sin x /\ cos y = cos x
                    ==> Cx (norm z) * complex (cos y,sin y) = z /\ --pi < y /\ y <= pi [sufficient6]
                proof
                  let y be real;
                  assume (--pi < y /\ y <= pi) /\ sin y = sin x /\ cos y = cos x [hyp2];
                  --pi < y [part] by MESON_TAC, hyp2;
                  y <= pi [part2] by MESON_TAC, hyp2;
                  sin y = sin x [part3] by MESON_TAC, hyp2;
                  cos y = cos x [part4] by MESON_TAC, hyp2;
                qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [CX_INJ; COMPLEX_DIV_LMUL; COMPLEX_NORM_ZERO]), hyp, given_fact, part, part2, part3, part4;
              qed by MATCH_MP_TAC MONO_EXISTS, sufficient6;
            qed by MP_TAC (SPEC (parse_term "x:real") SINCOS_PRINCIPAL_VALUE), hyp, given_fact, sufficient5;
          qed by ANTS_TAC, hyp, first2, second2;
        qed by MP_TAC (SPEC (parse_term "z / Cx(norm z)") COMPLEX_UNIMODULAR_POLAR), hyp, sufficient4;
      qed by SUBGOAL_THEN (parse_term "exp(ln(norm(z:complex))) = norm(z)") SUBST1_TAC, hyp, first, second;
    qed by REWRITE_TAC [cexp; EXISTS_COMPLEX], sufficient3;
  qed by CONV_TAC SELECT_CONV, hyp, sufficient2;
qed by REWRITE_TAC [clog], sufficient;
|miz}));;

let CEXP_CLOG = Miz3_inline.prove
 (`!z. ~(z = Cx(&0)) ==> cexp(clog z) = z`,
  ("@binding:Complex/complex_transc.ml:288:4:CEXP_CLOG:0", {miz|!(z:complex). (~(z = Cx (&0)) ==> cexp (clog z) = z) by SIMP_TAC [CLOG_WORKS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Unwinding number.                                                         *)
(* ------------------------------------------------------------------------- *)

let unwinding = new_definition
 `unwinding(z) = (z - clog(cexp z)) / (Cx(&2 * pi) * ii)`;;

let COMPLEX_II_NZ = Miz3_inline.prove
 (`~(ii = Cx(&0))`,
  ("@binding:Complex/complex_transc.ml:299:4:COMPLEX_II_NZ:0", {miz|~(ii = Cx (&0)) by (MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);
|miz}));;

let UNWINDING_2PI = Miz3_inline.prove
 (`Cx(&2 * pi) * ii * unwinding(z) = z - clog(cexp z)`,
  ("@binding:Complex/complex_transc.ml:303:4:UNWINDING_2PI:0", {miz|parameter z be complex;
(complex_mul:complex->complex->complex)
((Cx:real->complex)
((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
((complex_mul:complex->complex->complex) (ii:complex)
((unwinding:complex->complex) (z:complex))) =
(complex_sub:complex->complex->complex) (z:complex)
((clog:complex->complex) ((cexp:complex->complex) (z:complex))) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (pi:real)
  ==> ~((real_mul:real->real->real) ((real_of_num:num->real)2)
        (pi:real) =
        (real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  ~((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real) =
    (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PI_POS),2;
  ~((complex_mul:complex->complex->complex)
    ((Cx:real->complex)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
    (ii:complex) =
    (Cx:real->complex) ((real_of_num:num->real)0)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_ENTIRE; CX_INJ; COMPLEX_II_NZ]),3;
  (complex_mul:complex->complex->complex)
  ((complex_mul:complex->complex->complex)
   ((Cx:real->complex)
   ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  (ii:complex))
  ((complex_div:complex->complex->complex)
   ((complex_sub:complex->complex->complex) (z:complex)
   ((clog:complex->complex) ((cexp:complex->complex) (z:complex))))
  ((complex_mul:complex->complex->complex)
   ((Cx:real->complex)
   ((real_mul:real->real->real) ((real_of_num:num->real)2) (pi:real)))
  (ii:complex))) =
  (complex_sub:complex->complex->complex) (z:complex)
  ((clog:complex->complex) ((cexp:complex->complex) (z:complex))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC COMPLEX_DIV_LMUL),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [unwinding; COMPLEX_MUL_ASSOC]),5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An example of how to get nice identities with unwinding number.           *)
(* ------------------------------------------------------------------------- *)

let CLOG_MUL = Miz3_inline.prove
 (`!w z. ~(w = Cx(&0)) /\ ~(z = Cx(&0))
           ==> clog(w * z) =
               clog(w) + clog(z) -
               Cx(&2 * pi) * ii * unwinding(clog w + clog z)`,
  ("@binding:Complex/complex_transc.ml:314:4:CLOG_MUL:0", {miz|!(w:complex) (z:complex).
    ~((w:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (clog:complex->complex)
        ((complex_mul:complex->complex->complex) (w:complex)
        (z:complex)) =
        (complex_add:complex->complex->complex)
        ((clog:complex->complex) (w:complex))
        ((complex_sub:complex->complex->complex)
         ((clog:complex->complex) (z:complex))
        ((complex_mul:complex->complex->complex)
         ((Cx:real->complex)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (pi:real)))
        ((complex_mul:complex->complex->complex) (ii:complex)
        ((unwinding:complex->complex)
        ((complex_add:complex->complex->complex)
         ((clog:complex->complex) (w:complex))
        ((clog:complex->complex) (z:complex))))))) [1]
proof
  !(w:complex) (z:complex).
      ~((w:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
      ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (clog:complex->complex)
          ((complex_mul:complex->complex->complex) (w:complex)
          (z:complex)) =
          (clog:complex->complex)
          ((cexp:complex->complex)
          ((complex_add:complex->complex->complex)
           ((clog:complex->complex) (w:complex))
          ((clog:complex->complex) (z:complex)))) [2]
    by ASM_SIMP_TAC [CEXP_ADD; CEXP_CLOG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [UNWINDING_2PI;
  COMPLEX_RING
    (parse_term
       "(complex_add:complex->complex->complex) (w:complex)\n((complex_sub:complex->complex->complex) (z:complex)\n((complex_sub:complex->complex->complex)\n ((complex_add:complex->complex->complex) (w:complex) (z:complex))\n(c:complex))) =\n(c:complex)")]),2;
|miz}));;

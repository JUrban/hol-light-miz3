(* ========================================================================= *)
(* Fundamental theorem of algebra.                                           *)
(* ========================================================================= *)

needs "Complex/complex_transc.ml";;
needs "Complex/cpoly.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A cute trick to reduce magnitude of unimodular number.                    *)
(* ------------------------------------------------------------------------- *)

let SQRT_SOS_LT_1 = Miz3_inline.prove
 (`!x y. sqrt(x pow 2 + y pow 2) < &1 <=> x pow 2 + y pow 2 < &1`,
  ("@binding:Complex/fundamental.ml:14:4:SQRT_SOS_LT_1:0", {miz|!(x:real) (y:real). (sqrt (x pow 2 + y pow 2) < &1 <=> x pow 2 + y pow 2 < &1)
proof
  let x y be real;
  sqrt (x pow 2 + y pow 2) < sqrt (&1) <=> x pow 2 + y pow 2 < &1 [sufficient] by (REWRITE_TAC [REAL_POW_2] THEN SIMP_TAC [SQRT_MONO_LT_EQ; REAL_POS; REAL_LE_ADD; REAL_LE_SQUARE]);
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM SQRT_1], sufficient;
|miz}));;

let SQRT_SOS_EQ_1 = Miz3_inline.prove
 (`!x y. (sqrt(x pow 2 + y pow 2) = &1) <=> (x pow 2 + y pow 2 = &1)`,
  ("@binding:Complex/fundamental.ml:21:4:SQRT_SOS_EQ_1:0", {miz|!(x:real) (y:real). (sqrt (x pow 2 + y pow 2) = &1 <=> x pow 2 + y pow 2 = &1)
proof
  let x y be real;
  sqrt (x pow 2 + y pow 2) = sqrt (&1) <=> x pow 2 + y pow 2 = &1 [sufficient] by (REWRITE_TAC [REAL_POW_2] THEN SIMP_TAC [SQRT_INJ; REAL_POS; REAL_LE_ADD; REAL_LE_SQUARE]);
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM SQRT_1], sufficient;
|miz}));;

let UNIMODULAR_REDUCE_NORM = Miz3_inline.prove
 (`!z. (norm(z) = &1)
       ==> norm(z + Cx(&1)) < &1 \/
           norm(z - Cx(&1)) < &1 \/
           norm(z + ii) < &1 \/
           norm(z - ii) < &1`,
  ("@binding:Complex/fundamental.ml:28:4:UNIMODULAR_REDUCE_NORM:0", {miz|!(z:complex).
    (complex_norm:complex->real) (z:complex) = (real_of_num:num->real)1
    ==> (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex) (z:complex)
        ((Cx:real->complex) ((real_of_num:num->real)1))))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_sub:complex->complex->complex) (z:complex)
        ((Cx:real->complex) ((real_of_num:num->real)1))))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex) (z:complex)
        (ii:complex)))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_sub:complex->complex->complex) (z:complex)
        (ii:complex)))
        ((real_of_num:num->real)1) [1]
proof
  let z be complex;
  (real_add:real->real->real)
  ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
  ((Re:complex->real) (z:complex)))
  ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
  ((Im:complex->real) (z:complex))) =
  (real_of_num:num->real)1
  ==> (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((real_of_num:num->real)1)))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1))))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
       ((real_neg:real->real) ((real_of_num:num->real)1))))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      ((real_neg:real->real) ((real_of_num:num->real)1)))))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_of_num:num->real)1)))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1))))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
       ((real_neg:real->real) ((real_of_num:num->real)1))))
      ((real_mul:real->real->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      ((real_neg:real->real) ((real_of_num:num->real)1)))))
      ((real_of_num:num->real)1) [2]
  proof
    assume (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((Re:complex->real) (z:complex))
           ((Re:complex->real) (z:complex)))
           ((real_mul:real->real->real)
            ((Im:complex->real) (z:complex))
           ((Im:complex->real) (z:complex))) =
           (real_of_num:num->real)1 [3];
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((Im:complex->real) (z:complex))))
    ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((Re:complex->real) (z:complex))))
        ((real_of_num:num->real)1)
    ==> (F:bool) [4]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((Im:complex->real) (z:complex))))
             ((real_of_num:num->real)1) [5];
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((Re:complex->real) (z:complex))))
             ((real_of_num:num->real)1) [6];
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_abs:real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Re:complex->real) (z:complex))))
      2)
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_abs:real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Im:complex->real) (z:complex))))
      2)
      ((real_of_num:num->real)1) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [REAL_POW_1_LE; REAL_ABS_POS]),6,5;
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Re:complex->real) (z:complex)))
      2)
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Im:complex->real) (z:complex)))
      2)
      ((real_of_num:num->real)1) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS]),6,5,7;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((Re:complex->real) (z:complex))))
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((Im:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((Im:complex->real) (z:complex))))
      ((real_of_num:num->real)1) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_2]),6,5,8;
      ~((real_add:real->real->real)
        ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
        ((Re:complex->real) (z:complex)))
        ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
        ((Im:complex->real) (z:complex))) =
        (real_of_num:num->real)1) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(&2 * r) * (&2 * r) <= &1 /\\ (&2 * i) * (&2 * i) <= &1\n    ==> ~(r * r + i * i = &1)"))),6,5,9;
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
      ((Re:complex->real) (z:complex)))
      ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
      ((Im:complex->real) (z:complex))) =
      (real_of_num:num->real)1
      ==> (F:bool) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),6,5,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "Re z * Re z + Im z * Im z = &1")),3,6,5,11;
    ~((real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((Re:complex->real) (z:complex))))
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((Im:complex->real) (z:complex))))
      ((real_of_num:num->real)1)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_neg:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((Re:complex->real) (z:complex))))
    ((real_neg:real->real) ((real_of_num:num->real)1))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((Re:complex->real) (z:complex)))
    ((real_neg:real->real) ((real_of_num:num->real)1))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_neg:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((Im:complex->real) (z:complex))))
    ((real_neg:real->real) ((real_of_num:num->real)1))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((Im:complex->real) (z:complex)))
    ((real_neg:real->real) ((real_of_num:num->real)1))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "~(abs(a) <= &1 /\\ abs(b) <= &1)\n     ==> &0 < --a + --(&1) \\/ &0 < a + --(&1) \\/\n         &0 < --b + --(&1) \\/ &0 < b + --(&1)"))),3,12;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_neg:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((real_of_num:num->real)1))))
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((real_of_num:num->real)1)))
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_neg:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((real_of_num:num->real)1))))
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((real_of_num:num->real)1)))
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_RID]),3,13;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Re:complex->real) (z:complex))
     ((real_neg:real->real) ((real_of_num:num->real)1))))
    ((real_mul:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_neg:real->real) ((real_of_num:num->real)1))))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)1)))) \/
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_mul:real->real->real) ((Im:complex->real) (z:complex))
     ((real_neg:real->real) ((real_of_num:num->real)1))))
    ((real_mul:real->real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))
    ((real_neg:real->real) ((real_of_num:num->real)1))))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_NEG_ADD; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),3,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 + x < &1 <=> &0 < --x")]),3,15;
  (real_add:real->real->real)
  ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
  ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2) =
  (real_of_num:num->real)1
  ==> (real_lt:real->real->bool)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_add:real->real->real) ((Re:complex->real) (z:complex))
        ((real_of_num:num->real)1))
       2)
      ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_add:real->real->real) ((Re:complex->real) (z:complex))
        ((real_neg:real->real) ((real_of_num:num->real)1)))
       2)
      ((real_pow:real->num->real) ((Im:complex->real) (z:complex)) 2))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((Im:complex->real) (z:complex))
       ((real_of_num:num->real)1))
      2))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((Re:complex->real) (z:complex)) 2)
      ((real_pow:real->num->real)
       ((real_add:real->real->real) ((Im:complex->real) (z:complex))
       ((real_neg:real->real) ((real_of_num:num->real)1)))
      2))
      ((real_of_num:num->real)1) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_POW_2;
  REAL_ARITH
    (parse_term
       "a * a + (b + c) * (b + c) =\n                       (a * a + b * b) + (&2 * b * c + c * c)");
  REAL_ARITH
    (parse_term
       "(b + c) * (b + c) + a * a =\n                       (b * b + a * a) + (&2 * b * c + c * c)")]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [ii;
  CX_DEF;
  complex_add;
  complex_sub;
  complex_neg;
  complex_norm;
  RE;
  IM;
  REAL_ADD_RID;
  REAL_NEG_0;
  SQRT_SOS_LT_1;
  SQRT_SOS_EQ_1]),16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we can always reduce modulus of 1 + b z^n if nonzero                *)
(* ------------------------------------------------------------------------- *)

let REDUCE_POLY_SIMPLE = Miz3_inline.prove
 (`!b n. ~(b = Cx(&0)) /\ ~(n = 0)
         ==> ?z. norm(Cx(&1) + b * z pow n) < &1`,
  ("@binding:Complex/fundamental.ml:61:4:REDUCE_POLY_SIMPLE:0", {miz|!(b:complex) (n:num).
    ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
    ~((n:num) = 0)
    ==> (?(z:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (b:complex)
             ((complex_pow:complex->num->complex) (z:complex) (n:num)))))
             ((real_of_num:num->real)1)) [1]
proof
  let b be complex;
  !(n:num).
      ~((n:num) = 0)
      ==> ~((b:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (!(m:num).
               (m:num) < (n:num)
               ==> ~((b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
                   ~((m:num) = 0)
               ==> (?(z:complex).
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((complex_add:complex->complex->complex)
                         ((Cx:real->complex)
                         ((real_of_num:num->real)1))
                        ((complex_mul:complex->complex->complex)
                         (b:complex)
                        ((complex_pow:complex->num->complex)
                         (z:complex)
                        (m:num)))))
                        ((real_of_num:num->real)1)))
      ==> (?(z:complex).
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
               ((complex_mul:complex->complex->complex) (b:complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (n:num)))))
               ((real_of_num:num->real)1)) [2]
  proof
    let n be num;
    assume ~((n:num) = 0) [3];
    assume ~((b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [4];
    assume !(m:num).
               (m:num) < (n:num)
               ==> ~((b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
                   ~((m:num) = 0)
               ==> (?(z:complex).
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((complex_add:complex->complex->complex)
                         ((Cx:real->complex)
                         ((real_of_num:num->real)1))
                        ((complex_mul:complex->complex->complex)
                         (b:complex)
                        ((complex_pow:complex->num->complex)
                         (z:complex)
                        (m:num)))))
                        ((real_of_num:num->real)1)) [5];
    (EVEN:num->bool) (n:num)
    ==> (?(z:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (b:complex)
             ((complex_pow:complex->num->complex) (z:complex) (n:num)))))
             ((real_of_num:num->real)1)) [6]
    proof
      assume (EVEN:num->bool) (n:num) [7];
      !(m:num).
          ~(2 * (m:num) = 0)
          ==> ~((b:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (!(m':num).
                   (m':num) < 2 * (m:num)
                   ==> ~((b:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) /\
                       ~((m':num) = 0)
                   ==> (?(z:complex).
                            (real_lt:real->real->bool)
                            ((complex_norm:complex->real)
                            ((complex_add:complex->complex->complex)
                             ((Cx:real->complex)
                             ((real_of_num:num->real)1))
                            ((complex_mul:complex->complex->complex)
                             (b:complex)
                            ((complex_pow:complex->num->complex)
                             (z:complex)
                            (m':num)))))
                            ((real_of_num:num->real)1)))
          ==> (?(z:complex).
                   (real_lt:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex)
                    ((Cx:real->complex) ((real_of_num:num->real)1))
                   ((complex_mul:complex->complex->complex) (b:complex)
                   ((complex_pow:complex->num->complex) (z:complex)
                   (2 * (m:num))))))
                   ((real_of_num:num->real)1)) [8]
      proof
        let m be num;
        assume ~(2 * (m:num) = 0) [9];
        assume ~((b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [10];
        assume !(m':num).
                 (m':num) < 2 * (m:num)
                 ==> ~((b:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) /\
                     ~((m':num) = 0)
                 ==> (?(z:complex).
                          (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_add:complex->complex->complex)
                           ((Cx:real->complex)
                           ((real_of_num:num->real)1))
                          ((complex_mul:complex->complex->complex)
                           (b:complex)
                          ((complex_pow:complex->num->complex)
                           (z:complex)
                          (m':num)))))
                          ((real_of_num:num->real)1)) [11];
        !(w:complex).
            (real_lt:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex)
             ((Cx:real->complex) ((real_of_num:num->real)1))
            ((complex_mul:complex->complex->complex) (b:complex)
            ((complex_pow:complex->num->complex) (w:complex) (m:num)))))
            ((real_of_num:num->real)1)
            ==> (?(z:complex).
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_add:complex->complex->complex)
                      ((Cx:real->complex) ((real_of_num:num->real)1))
                     ((complex_mul:complex->complex->complex)
                      (b:complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (2 * (m:num))))))
                     ((real_of_num:num->real)1)) [12]
        proof
          let w be complex;
          assume (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (b:complex)
                 ((complex_pow:complex->num->complex) (w:complex)
                 (m:num)))))
                 ((real_of_num:num->real)1) [13];
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_pow:complex->num->complex)
           ((csqrt:complex->complex) (w:complex))
          (2 * (m:num))))))
          ((real_of_num:num->real)1) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM COMPLEX_POW_POW; CSQRT]),10,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "csqrt w")),10,9,13,14;
        (?(z:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (b:complex)
             ((complex_pow:complex->num->complex) (z:complex) (m:num)))))
             ((real_of_num:num->real)1))
        ==> (?(z:complex).
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (b:complex)
                 ((complex_pow:complex->num->complex) (z:complex)
                 (2 * (m:num))))))
                 ((real_of_num:num->real)1)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "w:complex"))),10,9,12;
        ((m:num) < 2 * (m:num)
         ==> ~((b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             ~((m:num) = 0)
         ==> (?(z:complex).
                  (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_add:complex->complex->complex)
                   ((Cx:real->complex) ((real_of_num:num->real)1))
                  ((complex_mul:complex->complex->complex) (b:complex)
                  ((complex_pow:complex->num->complex) (z:complex)
                  (m:num)))))
                  ((real_of_num:num->real)1)))
        ==> (?(z:complex).
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (b:complex)
                 ((complex_pow:complex->num->complex) (z:complex)
                 (2 * (m:num))))))
                 ((real_of_num:num->real)1)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(2 * m = 0) ==> m < 2 * m /\\ ~(m = 0)")]),10,9,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),11,10,9,16;
      (?(m:num). (n:num) = 2 * (m:num))
      ==> (?(z:complex).
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
               ((complex_mul:complex->complex->complex) (b:complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (n:num)))))
               ((real_of_num:num->real)1)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC)),5,4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS]))),5,4,3,7,17;
    ~(EVEN:num->bool) (n:num)
    ==> (?(z:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_add:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))
             ((complex_mul:complex->complex->complex) (b:complex)
             ((complex_pow:complex->num->complex) (z:complex) (n:num)))))
             ((real_of_num:num->real)1)) [18]
    proof
      assume ~(EVEN:num->bool) (n:num) [19];
      (real_div:real->real->real)
      ((real_abs:real->real)
      ((complex_norm:complex->real) (b:complex)))
      ((complex_norm:complex->real) (b:complex)) =
      (real_of_num:num->real)1 [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [COMPLEX_ABS_NORM; REAL_DIV_REFL; COMPLEX_NORM_ZERO]),5,4,3,19;
      (complex_norm:complex->real)
      ((complex_div:complex->complex->complex)
       ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
      (b:complex)) =
      (real_of_num:num->real)1 [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX]),5,4,3,19,20;
      (real_lt:real->real->bool)
      ((complex_norm:complex->real)
      ((complex_add:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
       (b:complex))
      ((Cx:real->complex) ((real_of_num:num->real)1))))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((complex_norm:complex->real)
      ((complex_sub:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
       (b:complex))
      ((Cx:real->complex) ((real_of_num:num->real)1))))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((complex_norm:complex->real)
      ((complex_add:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
       (b:complex))
      (ii:complex)))
      ((real_of_num:num->real)1) \/
      (real_lt:real->real->bool)
      ((complex_norm:complex->real)
      ((complex_sub:complex->complex->complex)
       ((complex_div:complex->complex->complex)
        ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
       (b:complex))
      (ii:complex)))
      ((real_of_num:num->real)1)
      ==> (?(z:complex).
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
               ((complex_mul:complex->complex->complex) (b:complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (n:num)))))
               ((real_of_num:num->real)1)) [22]
      proof
        assume (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((complex_div:complex->complex->complex)
                 ((Cx:real->complex)
                 ((complex_norm:complex->real) (b:complex)))
                (b:complex))
               ((Cx:real->complex) ((real_of_num:num->real)1))))
               ((real_of_num:num->real)1) \/
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex)
                ((complex_div:complex->complex->complex)
                 ((Cx:real->complex)
                 ((complex_norm:complex->real) (b:complex)))
                (b:complex))
               ((Cx:real->complex) ((real_of_num:num->real)1))))
               ((real_of_num:num->real)1) \/
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((complex_div:complex->complex->complex)
                 ((Cx:real->complex)
                 ((complex_norm:complex->real) (b:complex)))
                (b:complex))
               (ii:complex)))
               ((real_of_num:num->real)1) \/
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex)
                ((complex_div:complex->complex->complex)
                 ((Cx:real->complex)
                 ((complex_norm:complex->real) (b:complex)))
                (b:complex))
               (ii:complex)))
               ((real_of_num:num->real)1) [23];
        !(m:num).
            (n:num) = (SUC:num->num) (2 * (m:num))
            ==> (complex_pow:complex->num->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
                ((SUC:num->num) (2 * (m:num))) =
                (Cx:real->complex) ((real_of_num:num->real)1) /\
                (complex_pow:complex->num->complex)
                ((complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1)))
                ((SUC:num->num) (2 * (m:num))) =
                (complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1)) /\
                ((complex_pow:complex->num->complex) (ii:complex)
                 ((SUC:num->num) (2 * (m:num))) =
                 (ii:complex) /\
                 (complex_pow:complex->num->complex)
                 ((complex_neg:complex->complex) (ii:complex))
                 ((SUC:num->num) (2 * (m:num))) =
                 (complex_neg:complex->complex) (ii:complex) \/
                 (complex_pow:complex->num->complex) (ii:complex)
                 ((SUC:num->num) (2 * (m:num))) =
                 (complex_neg:complex->complex) (ii:complex) /\
                 (complex_pow:complex->num->complex)
                 ((complex_neg:complex->complex) (ii:complex))
                 ((SUC:num->num) (2 * (m:num))) =
                 (ii:complex)) [24]
        proof
          let m be num;
          (EVEN:num->bool) (m:num)
          ==> (complex_mul:complex->complex->complex) (ii:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)) =
              (ii:complex) /\
              (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (ii:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))) =
              (complex_neg:complex->complex) (ii:complex) \/
              (complex_mul:complex->complex->complex) (ii:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)) =
              (complex_neg:complex->complex) (ii:complex) /\
              (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (ii:complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))) =
              (ii:complex) [25]
          proof
            assume (EVEN:num->bool) (m:num) [26];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_MUL_RID; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG]),5,4,3,23,26;
          ~(EVEN:num->bool) (m:num)
          ==> (complex_mul:complex->complex->complex) (ii:complex)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))) =
              (ii:complex) /\
              (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (ii:complex)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)))) =
              (complex_neg:complex->complex) (ii:complex) \/
              (complex_mul:complex->complex->complex) (ii:complex)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1))) =
              (complex_neg:complex->complex) (ii:complex) /\
              (complex_neg:complex->complex)
              ((complex_mul:complex->complex->complex) (ii:complex)
              ((complex_neg:complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)1)))) =
              (ii:complex) [27]
          proof
            assume ~(EVEN:num->bool) (m:num) [28];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_MUL_RID; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG]),5,4,3,23,28;
          (complex_mul:complex->complex->complex) (ii:complex)
          (if (EVEN:num->bool) (m:num)
           then (Cx:real->complex) ((real_of_num:num->real)1)
           else (complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))) =
          (ii:complex) /\
          (complex_neg:complex->complex)
          ((complex_mul:complex->complex->complex) (ii:complex)
          (if (EVEN:num->bool) (m:num)
           then (Cx:real->complex) ((real_of_num:num->real)1)
           else (complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1)))) =
          (complex_neg:complex->complex) (ii:complex) \/
          (complex_mul:complex->complex->complex) (ii:complex)
          (if (EVEN:num->bool) (m:num)
           then (Cx:real->complex) ((real_of_num:num->real)1)
           else (complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))) =
          (complex_neg:complex->complex) (ii:complex) /\
          (complex_neg:complex->complex)
          ((complex_mul:complex->complex->complex) (ii:complex)
          (if (EVEN:num->bool) (m:num)
           then (Cx:real->complex) ((real_of_num:num->real)1)
           else (complex_neg:complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1)))) =
          (ii:complex) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,23,25,27;
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_pow:complex->num->complex)
           ((complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
           2)
          (m:num)) =
          (Cx:real->complex) ((real_of_num:num->real)1) /\
          (complex_neg:complex->complex)
          ((complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_pow:complex->num->complex)
           ((complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
           2)
          (m:num))) =
          (complex_neg:complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1)) /\
          ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex)
            ((complex_pow:complex->num->complex) (ii:complex) 2)
           (m:num)) =
           (ii:complex) /\
           (complex_neg:complex->complex)
           ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex)
            ((complex_pow:complex->num->complex) (ii:complex) 2)
           (m:num))) =
           (complex_neg:complex->complex) (ii:complex) \/
           (complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex)
            ((complex_pow:complex->num->complex) (ii:complex) 2)
           (m:num)) =
           (complex_neg:complex->complex) (ii:complex) /\
           (complex_neg:complex->complex)
           ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex)
            ((complex_pow:complex->num->complex) (ii:complex) 2)
           (m:num))) =
           (ii:complex)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [COMPLEX_POW_ONE; COMPLEX_POW_II_2; COMPLEX_MUL_LID; COMPLEX_POW_NEG]),5,4,3,23,29;
          (complex_mul:complex->complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_pow:complex->num->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (2 * (m:num))) =
          (Cx:real->complex) ((real_of_num:num->real)1) /\
          (complex_neg:complex->complex)
          ((complex_mul:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_pow:complex->num->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          (2 * (m:num)))) =
          (complex_neg:complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1)) /\
          ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex) (ii:complex)
           (2 * (m:num))) =
           (ii:complex) /\
           (complex_neg:complex->complex)
           ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex) (ii:complex)
           (2 * (m:num)))) =
           (complex_neg:complex->complex) (ii:complex) \/
           (complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex) (ii:complex)
           (2 * (m:num))) =
           (complex_neg:complex->complex) (ii:complex) /\
           (complex_neg:complex->complex)
           ((complex_mul:complex->complex->complex) (ii:complex)
           ((complex_pow:complex->num->complex) (ii:complex)
           (2 * (m:num)))) =
           (ii:complex)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_POW_POW]),5,4,3,23,30;
          (complex_pow:complex->num->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1))
          ((SUC:num->num) (2 * (m:num))) =
          (Cx:real->complex) ((real_of_num:num->real)1) /\
          (complex_pow:complex->num->complex)
          ((complex_neg:complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1)))
          ((SUC:num->num) (2 * (m:num))) =
          (complex_neg:complex->complex)
          ((Cx:real->complex) ((real_of_num:num->real)1)) /\
          ((complex_pow:complex->num->complex) (ii:complex)
           ((SUC:num->num) (2 * (m:num))) =
           (ii:complex) /\
           (complex_pow:complex->num->complex)
           ((complex_neg:complex->complex) (ii:complex))
           ((SUC:num->num) (2 * (m:num))) =
           (complex_neg:complex->complex) (ii:complex) \/
           (complex_pow:complex->num->complex) (ii:complex)
           ((SUC:num->num) (2 * (m:num))) =
           (complex_neg:complex->complex) (ii:complex) /\
           (complex_pow:complex->num->complex)
           ((complex_neg:complex->complex) (ii:complex))
           ((SUC:num->num) (2 * (m:num))) =
           (ii:complex)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [complex_pow; COMPLEX_POW_NEG; EVEN; EVEN_MULT; ARITH_EVEN]),5,4,3,23,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,23,32;
        (ODD:num->bool) (n:num)
        ==> (complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
            (n:num) =
            (Cx:real->complex) ((real_of_num:num->real)1) /\
            (complex_pow:complex->num->complex)
            ((complex_neg:complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1)))
            (n:num) =
            (complex_neg:complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1)) /\
            ((complex_pow:complex->num->complex) (ii:complex) (n:num) =
             (ii:complex) /\
             (complex_pow:complex->num->complex)
             ((complex_neg:complex->complex) (ii:complex))
             (n:num) =
             (complex_neg:complex->complex) (ii:complex) \/
             (complex_pow:complex->num->complex) (ii:complex) (n:num) =
             (complex_neg:complex->complex) (ii:complex) /\
             (complex_pow:complex->num->complex)
             ((complex_neg:complex->complex) (ii:complex))
             (n:num) =
             (ii:complex)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM]),5,4,3,23,24;
        (complex_pow:complex->num->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1))
        (n:num) =
        (Cx:real->complex) ((real_of_num:num->real)1) /\
        (complex_pow:complex->num->complex)
        ((complex_neg:complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1)))
        (n:num) =
        (complex_neg:complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1)) /\
        ((complex_pow:complex->num->complex) (ii:complex) (n:num) =
         (ii:complex) /\
         (complex_pow:complex->num->complex)
         ((complex_neg:complex->complex) (ii:complex))
         (n:num) =
         (complex_neg:complex->complex) (ii:complex) \/
         (complex_pow:complex->num->complex) (ii:complex) (n:num) =
         (complex_neg:complex->complex) (ii:complex) /\
         (complex_pow:complex->num->complex)
         ((complex_neg:complex->complex) (ii:complex))
         (n:num) =
         (ii:complex)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EVEN]))),5,4,3,19,23,33;
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex)
         ((complex_div:complex->complex->complex)
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))
         (b:complex))
        ((Cx:real->complex) ((real_of_num:num->real)1))))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex)
         ((complex_div:complex->complex->complex)
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))
         (b:complex))
        ((complex_neg:complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1)))))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex)
         ((complex_div:complex->complex->complex)
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))
         (b:complex))
        (ii:complex)))
        ((real_of_num:num->real)1) \/
        (real_lt:real->real->bool)
        ((complex_norm:complex->real)
        ((complex_add:complex->complex->complex)
         ((complex_div:complex->complex->complex)
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))
         (b:complex))
        ((complex_neg:complex->complex) (ii:complex))))
        ((real_of_num:num->real)1)
        ==> (complex_pow:complex->num->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1))
            (n:num) =
            (Cx:real->complex) ((real_of_num:num->real)1) /\
            (complex_pow:complex->num->complex)
            ((complex_neg:complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1)))
            (n:num) =
            (complex_neg:complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)1)) /\
            ((complex_pow:complex->num->complex) (ii:complex) (n:num) =
             (ii:complex) /\
             (complex_pow:complex->num->complex)
             ((complex_neg:complex->complex) (ii:complex))
             (n:num) =
             (complex_neg:complex->complex) (ii:complex) \/
             (complex_pow:complex->num->complex) (ii:complex) (n:num) =
             (complex_neg:complex->complex) (ii:complex) /\
             (complex_pow:complex->num->complex)
             ((complex_neg:complex->complex) (ii:complex))
             (n:num) =
             (ii:complex))
        ==> (?(v:complex).
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((complex_pow:complex->num->complex) (v:complex)
                 (n:num))))
                 ((real_of_num:num->real)1)) [35]
        proof
          assume (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((Cx:real->complex) ((real_of_num:num->real)1))))
                 ((real_of_num:num->real)1) \/
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((complex_neg:complex->complex)
                 ((Cx:real->complex) ((real_of_num:num->real)1)))))
                 ((real_of_num:num->real)1) \/
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 (ii:complex)))
                 ((real_of_num:num->real)1) \/
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((complex_neg:complex->complex) (ii:complex))))
                 ((real_of_num:num->real)1) [36];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,19,36;
        (complex_pow:complex->num->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1))
        (n:num) =
        (Cx:real->complex) ((real_of_num:num->real)1) /\
        (complex_pow:complex->num->complex)
        ((complex_neg:complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1)))
        (n:num) =
        (complex_neg:complex->complex)
        ((Cx:real->complex) ((real_of_num:num->real)1)) /\
        ((complex_pow:complex->num->complex) (ii:complex) (n:num) =
         (ii:complex) /\
         (complex_pow:complex->num->complex)
         ((complex_neg:complex->complex) (ii:complex))
         (n:num) =
         (complex_neg:complex->complex) (ii:complex) \/
         (complex_pow:complex->num->complex) (ii:complex) (n:num) =
         (complex_neg:complex->complex) (ii:complex) /\
         (complex_pow:complex->num->complex)
         ((complex_neg:complex->complex) (ii:complex))
         (n:num) =
         (ii:complex))
        ==> (?(v:complex).
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((complex_pow:complex->num->complex) (v:complex)
                 (n:num))))
                 ((real_of_num:num->real)1)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [complex_sub])),5,4,3,19,23,35;
        ?(v:complex).
            (real_lt:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex)
             ((complex_div:complex->complex->complex)
              ((Cx:real->complex)
              ((complex_norm:complex->real) (b:complex)))
             (b:complex))
            ((complex_pow:complex->num->complex) (v:complex) (n:num))))
            ((real_of_num:num->real)1) [38] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(complex_pow:complex->num->complex)\n((Cx:real->complex) ((real_of_num:num->real)1))\n(n:num) =\n(Cx:real->complex) ((real_of_num:num->real)1) /\\\n(complex_pow:complex->num->complex)\n((complex_neg:complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)1)))\n(n:num) =\n(complex_neg:complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)1)) /\\\n((complex_pow:complex->num->complex) (ii:complex) (n:num) = (ii:complex) /\\\n (complex_pow:complex->num->complex)\n ((complex_neg:complex->complex) (ii:complex))\n (n:num) =\n (complex_neg:complex->complex) (ii:complex) \\/\n (complex_pow:complex->num->complex) (ii:complex) (n:num) =\n (complex_neg:complex->complex) (ii:complex) /\\\n (complex_pow:complex->num->complex)\n ((complex_neg:complex->complex) (ii:complex))\n (n:num) =\n (ii:complex))")
  MP_TAC),5,4,3,19,23,34,37;
        !(v:complex).
            (real_lt:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex)
             ((complex_div:complex->complex->complex)
              ((Cx:real->complex)
              ((complex_norm:complex->real) (b:complex)))
             (b:complex))
            ((complex_pow:complex->num->complex) (v:complex) (n:num))))
            ((real_of_num:num->real)1)
            ==> (?(z:complex).
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_add:complex->complex->complex)
                      ((Cx:real->complex) ((real_of_num:num->real)1))
                     ((complex_mul:complex->complex->complex)
                      (b:complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (n:num)))))
                     ((real_of_num:num->real)1)) [39]
        proof
          let v be complex;
          assume (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_div:complex->complex->complex)
                   ((Cx:real->complex)
                   ((complex_norm:complex->real) (b:complex)))
                  (b:complex))
                 ((complex_pow:complex->num->complex) (v:complex)
                 (n:num))))
                 ((real_of_num:num->real)1) [40];
          ~(EVEN:num->bool) 0
          ==> (real_pow:real->num->real)
              ((root:num->real->real) 0
              ((complex_norm:complex->real) (b:complex)))
              0 =
              (complex_norm:complex->real) (b:complex) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [EVEN; ROOT_POW_POS; COMPLEX_NORM_POS]),5,4,3,23,40;
          !(n':num).
              (~(EVEN:num->bool) (n':num)
               ==> (real_pow:real->num->real)
                   ((root:num->real->real) (n':num)
                   ((complex_norm:complex->real) (b:complex)))
                   (n':num) =
                   (complex_norm:complex->real) (b:complex))
              ==> ~(EVEN:num->bool) ((SUC:num->num) (n':num))
              ==> (real_pow:real->num->real)
                  ((root:num->real->real) ((SUC:num->num) (n':num))
                  ((complex_norm:complex->real) (b:complex)))
                  ((SUC:num->num) (n':num)) =
                  (complex_norm:complex->real) (b:complex) [42]
          proof
            let n' be num;
            assume ~(EVEN:num->bool) (n':num)
                   ==> (real_pow:real->num->real)
                     ((root:num->real->real) (n':num)
                     ((complex_norm:complex->real) (b:complex)))
                     (n':num) =
                     (complex_norm:complex->real) (b:complex) [43];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [EVEN; ROOT_POW_POS; COMPLEX_NORM_POS]),5,4,3,23,40,43;
          !(n:num).
              ~(EVEN:num->bool) (n:num)
              ==> (real_pow:real->num->real)
                  ((root:num->real->real) (n:num)
                  ((complex_norm:complex->real) (b:complex)))
                  (n:num) =
                  (complex_norm:complex->real) (b:complex) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,23,40,41,42;
          ~(EVEN:num->bool) (n:num)
          ==> (real_pow:real->num->real)
              ((root:num->real->real) (n:num)
              ((complex_norm:complex->real) (b:complex)))
              (n:num) =
              (complex_norm:complex->real) (b:complex) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,3,23,40,44;
          (real_pow:real->num->real)
          ((root:num->real->real) (n:num)
          ((complex_norm:complex->real) (b:complex)))
          (n:num) =
          (complex_norm:complex->real) (b:complex) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(EVEN n)")),5,4,3,19,23,40,45;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           ((complex_inv:complex->complex) (b:complex)))
          ((complex_pow:complex->num->complex) (v:complex) (n:num))))
          ((real_of_num:num->real)1) [47]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM complex_div]),5,4,3,19,23,40;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           ((complex_inv:complex->complex) (b:complex)))
          ((complex_mul:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           ((complex_inv:complex->complex)
           ((Cx:real->complex)
           ((complex_norm:complex->real) (b:complex)))))
          ((complex_mul:complex->complex->complex)
           ((complex_mul:complex->complex->complex) (b:complex)
           ((complex_inv:complex->complex) (b:complex)))
          ((complex_pow:complex->num->complex) (v:complex) (n:num))))))
          ((real_of_num:num->real)1) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLEX_MUL_RINV; COMPLEX_MUL_LID; CX_INJ; COMPLEX_NORM_ZERO]),5,4,3,19,23,40,47;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           ((complex_inv:complex->complex) (b:complex)))
          ((complex_mul:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           ((complex_inv:complex->complex) (b:complex)))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_mul:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((complex_inv:complex->complex)
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))))))))
          ((real_of_num:num->real)1) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (m:complex) (b':complex))\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (p:complex) (m':complex))) =\n(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (m:complex) (m':complex))\n((complex_mul:complex->complex->complex)\n ((complex_mul:complex->complex->complex) (b:complex) (b':complex))\n(p:complex))")]),5,4,3,19,23,40,48;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex))))))))
          ((real_of_num:num->real)1) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01; complex_div]),5,4,3,19,23,40,49;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((complex_norm:complex->real)
          ((complex_div:complex->complex->complex)
           ((Cx:real->complex)
           ((complex_norm:complex->real) (b:complex)))
          (b:complex))) /\
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex))
          ((complex_mul:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex))))))))
          ((complex_norm:complex->real)
          ((complex_div:complex->complex->complex)
           ((Cx:real->complex)
           ((complex_norm:complex->real) (b:complex)))
          (b:complex))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(complex_norm:complex->real)\n((complex_div:complex->complex->complex)\n ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))\n(b:complex)) =\n(real_of_num:num->real)1")
  SUBST1_TAC),5,4,3,19,23,40,21,50;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((complex_norm:complex->real)
          ((complex_div:complex->complex->complex)
           ((Cx:real->complex)
           ((complex_norm:complex->real) (b:complex)))
          (b:complex))) /\
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((complex_mul:complex->complex->complex)
            ((complex_div:complex->complex->complex)
             ((Cx:real->complex)
             ((complex_norm:complex->real) (b:complex)))
            (b:complex))
           ((Cx:real->complex) ((real_of_num:num->real)1)))
          ((complex_mul:complex->complex->complex)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex))))))))
          ((real_mul:real->real->real)
           ((complex_norm:complex->real)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex)))
          ((real_of_num:num->real)1)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_RID; REAL_MUL_RID]),5,4,3,19,23,40,51;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((complex_norm:complex->real)
          ((complex_div:complex->complex->complex)
           ((Cx:real->complex)
           ((complex_norm:complex->real) (b:complex)))
          (b:complex))) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((complex_norm:complex->real)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex)))
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex))))))))
          ((real_mul:real->real->real)
           ((complex_norm:complex->real)
           ((complex_div:complex->complex->complex)
            ((Cx:real->complex)
            ((complex_norm:complex->real) (b:complex)))
           (b:complex)))
          ((real_of_num:num->real)1)) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_NORM_MUL; COMPLEX_ADD_LDISTRIB]),5,4,3,19,23,40,52;
          ?(x:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) (x:real)
              ((complex_norm:complex->real)
              ((complex_add:complex->complex->complex)
               ((Cx:real->complex) ((real_of_num:num->real)1))
              ((complex_mul:complex->complex->complex) (b:complex)
              ((complex_div:complex->complex->complex)
               ((complex_pow:complex->num->complex) (v:complex)
               (n:num))
              ((Cx:real->complex)
              ((complex_norm:complex->real) (b:complex))))))))
              ((real_mul:real->real->real) (x:real)
              ((real_of_num:num->real)1)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(complex_norm:complex->real)\n((complex_div:complex->complex->complex)\n ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))\n(b:complex))")),5,4,3,19,23,40,53;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((complex_norm:complex->real) (b:complex)))))))
          ((real_of_num:num->real)1) [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),5,4,3,19,23,40,54;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_div:complex->complex->complex)
           ((complex_pow:complex->num->complex) (v:complex) (n:num))
          ((Cx:real->complex)
          ((real_pow:real->num->real)
           ((root:num->real->real) (n:num)
           ((complex_norm:complex->real) (b:complex)))
          (n:num)))))))
          ((real_of_num:num->real)1) [56] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_pow:real->num->real)\n((root:num->real->real) (n:num) ((complex_norm:complex->real) (b:complex)))\n(n:num) =\n(complex_norm:complex->real) (b:complex)")
  SUBST1_TAC),5,4,3,19,23,40,46,55;
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_pow:complex->num->complex)
           ((complex_div:complex->complex->complex) (v:complex)
           ((Cx:real->complex)
           ((root:num->real->real) (n:num)
           ((complex_norm:complex->real) (b:complex)))))
          (n:num)))))
          ((real_of_num:num->real)1) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_DIV; GSYM CX_POW]),5,4,3,19,23,40,56;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(complex_div:complex->complex->complex) (v:complex)\n((Cx:real->complex)\n((root:num->real->real) (n:num) ((complex_norm:complex->real) (b:complex))))")),5,4,3,19,23,40,57;
        (?(v:complex).
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_add:complex->complex->complex)
              ((complex_div:complex->complex->complex)
               ((Cx:real->complex)
               ((complex_norm:complex->real) (b:complex)))
              (b:complex))
             ((complex_pow:complex->num->complex) (v:complex) (n:num))))
             ((real_of_num:num->real)1))
        ==> (?(z:complex).
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)1))
                 ((complex_mul:complex->complex->complex) (b:complex)
                 ((complex_pow:complex->num->complex) (z:complex)
                 (n:num)))))
                 ((real_of_num:num->real)1)) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:complex") ASSUME_TAC)),5,4,3,19,23,39;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?(v:complex).\n    (real_lt:real->real->bool)\n    ((complex_norm:complex->real)\n    ((complex_add:complex->complex->complex)\n     ((complex_div:complex->complex->complex)\n      ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))\n     (b:complex))\n    ((complex_pow:complex->num->complex) (v:complex) (n:num))))\n    ((real_of_num:num->real)1)")
  MP_TAC),5,4,3,19,23,38,58;
      ((complex_norm:complex->real)
       ((complex_div:complex->complex->complex)
        ((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))
       (b:complex)) =
       (real_of_num:num->real)1
       ==> (real_lt:real->real->bool)
           ((complex_norm:complex->real)
           ((complex_add:complex->complex->complex)
            ((complex_div:complex->complex->complex)
             ((Cx:real->complex)
             ((complex_norm:complex->real) (b:complex)))
            (b:complex))
           ((Cx:real->complex) ((real_of_num:num->real)1))))
           ((real_of_num:num->real)1) \/
           (real_lt:real->real->bool)
           ((complex_norm:complex->real)
           ((complex_sub:complex->complex->complex)
            ((complex_div:complex->complex->complex)
             ((Cx:real->complex)
             ((complex_norm:complex->real) (b:complex)))
            (b:complex))
           ((Cx:real->complex) ((real_of_num:num->real)1))))
           ((real_of_num:num->real)1) \/
           (real_lt:real->real->bool)
           ((complex_norm:complex->real)
           ((complex_add:complex->complex->complex)
            ((complex_div:complex->complex->complex)
             ((Cx:real->complex)
             ((complex_norm:complex->real) (b:complex)))
            (b:complex))
           (ii:complex)))
           ((real_of_num:num->real)1) \/
           (real_lt:real->real->bool)
           ((complex_norm:complex->real)
           ((complex_sub:complex->complex->complex)
            ((complex_div:complex->complex->complex)
             ((Cx:real->complex)
             ((complex_norm:complex->real) (b:complex)))
            (b:complex))
           (ii:complex)))
           ((real_of_num:num->real)1))
      ==> (?(z:complex).
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
               ((complex_mul:complex->complex->complex) (b:complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (n:num)))))
               ((real_of_num:num->real)1)) [59]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,19,21,22;
      ?(z:complex).
          (real_lt:real->real->bool)
          ((complex_norm:complex->real)
          ((complex_add:complex->complex->complex)
           ((Cx:real->complex) ((real_of_num:num->real)1))
          ((complex_mul:complex->complex->complex) (b:complex)
          ((complex_pow:complex->num->complex) (z:complex) (n:num)))))
          ((real_of_num:num->real)1) [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "(complex_div:complex->complex->complex)\n((Cx:real->complex) ((complex_norm:complex->real) (b:complex)))\n(b:complex)")
     UNIMODULAR_REDUCE_NORM)),5,4,3,19,59;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,4,3,19,60;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "EVEN(n)")),5,4,3,6,18;
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> ~((b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               ~((m:num) = 0)
           ==> (?(z:complex).
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((complex_add:complex->complex->complex)
                     ((Cx:real->complex) ((real_of_num:num->real)1))
                    ((complex_mul:complex->complex->complex)
                     (b:complex)
                    ((complex_pow:complex->num->complex) (z:complex)
                    (m:num)))))
                    ((real_of_num:num->real)1)))
      ==> ~((b:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          ~((n:num) = 0)
      ==> (?(z:complex).
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_add:complex->complex->complex)
                ((Cx:real->complex) ((real_of_num:num->real)1))
               ((complex_mul:complex->complex->complex) (b:complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (n:num)))))
               ((real_of_num:num->real)1)) [61]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),61;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas about polynomials.                                           *)
(* ------------------------------------------------------------------------- *)

let POLY_CMUL_MAP = Miz3_inline.prove
 (`!p c x. poly (MAP (( * ) c) p) x = c * poly p x`,
  ("@binding:Complex/fundamental.ml:118:4:POLY_CMUL_MAP:0", {miz|!(p:(complex)list) (c:complex) (x:complex).
    (poly:(complex)list->complex->complex)
    ((MAP:(complex->complex)->(complex)list->(complex)list)
     ((complex_mul:complex->complex->complex) (c:complex))
    (p:(complex)list))
    (x:complex) =
    (complex_mul:complex->complex->complex) (c:complex)
    ((poly:(complex)list->complex->complex) (p:(complex)list)
    (x:complex)) [1]
proof
  !(c:complex) (x:complex).
      (poly:(complex)list->complex->complex)
      ((MAP:(complex->complex)->(complex)list->(complex)list)
       ((complex_mul:complex->complex->complex) (c:complex))
      [])
      (x:complex) =
      (complex_mul:complex->complex->complex) (c:complex)
      ((poly:(complex)list->complex->complex) [] (x:complex)) [2]
    by REWRITE_TAC [MAP; poly; COMPLEX_MUL_RZERO];
  !(h:complex) (t:(complex)list).
      (!(c:complex) (x:complex).
           (poly:(complex)list->complex->complex)
           ((MAP:(complex->complex)->(complex)list->(complex)list)
            ((complex_mul:complex->complex->complex) (c:complex))
           (t:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex) (c:complex)
           ((poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex)))
      ==> (!(c:complex) (x:complex).
               (poly:(complex)list->complex->complex)
               ((MAP:(complex->complex)->(complex)list->(complex)list)
                ((complex_mul:complex->complex->complex) (c:complex))
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)))
               (x:complex) =
               (complex_mul:complex->complex->complex) (c:complex)
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (x:complex))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(c:complex) (x:complex).
               (poly:(complex)list->complex->complex)
               ((MAP:(complex->complex)->(complex)list->(complex)list)
                ((complex_mul:complex->complex->complex) (c:complex))
               (t:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex) (c:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (x:complex)) [4];
    !(c:complex) (x:complex).
        (complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        (h:complex))
        ((complex_mul:complex->complex->complex) (x:complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))) =
        (complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        (h:complex))
        ((complex_mul:complex->complex->complex) (c:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_MUL_AC]),4;
    !(c:complex) (x:complex).
        (complex_add:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (c:complex)
        (h:complex))
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex)
         ((MAP:(complex->complex)->(complex)list->(complex)list)
          ((complex_mul:complex->complex->complex) (c:complex))
         (t:(complex)list))
        (x:complex))) =
        (complex_mul:complex->complex->complex) (c:complex)
        ((complex_add:complex->complex->complex) (h:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_ADD_LDISTRIB]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; poly; COMPLEX_MUL_RZERO]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_0 = Miz3_inline.prove
 (`!p x. ALL (\b. b = Cx(&0)) p ==> (poly p x = Cx(&0))`,
  ("@binding:Complex/fundamental.ml:123:4:POLY_0:0", {miz|!(p:(complex)list) (x:complex). (ALL (\b. b = Cx (&0)) p ==> poly p x = Cx (&0))
proof
  set P = (\p:(complex)list. forall x. ALL (\b. b = Cx (&0)) p ==> poly p x = Cx (&0));
  (P []) [empty] by SIMP_TAC, poly;
  now [step]
    let h be complex;
    let t be (complex)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, COMPLEX_ADD_RID, COMPLEX_MUL_RZERO, poly, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let POLY_BOUND_EXISTS = Miz3_inline.prove
 (`!p r. ?m. &0 < m /\ !z. norm(z) <= r ==> norm(poly p z) <= m`,
  ("@binding:Complex/fundamental.ml:128:4:POLY_BOUND_EXISTS:0", {miz|!(p:(complex)list) (r:real).
    ?(m:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (m:real) /\
        (!(z:complex).
             (real_le:real->real->bool)
             ((complex_norm:complex->real) (z:complex))
             (r:real)
             ==> (real_le:real->real->bool)
                 ((complex_norm:complex->real)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (z:complex)))
                 (m:real)) [1]
proof
  !(r:real) (p:(complex)list).
      ?(m:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (m:real) /\
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real)
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (z:complex)))
                   (m:real)) [2]
  proof
    let r be real;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (!(z:complex).
         (real_le:real->real->bool)
         ((complex_norm:complex->real) (z:complex))
         (r:real)
         ==> (real_le:real->real->bool)
             ((real_abs:real->real) ((real_of_num:num->real)0))
             ((real_of_num:num->real)1)) [3]
      by REWRITE_TAC [REAL_ABS_NUM; REAL_LT_01; REAL_POS];
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (!(z:complex).
         (real_le:real->real->bool)
         ((complex_norm:complex->real) (z:complex))
         (r:real)
         ==> (real_le:real->real->bool)
             ((complex_norm:complex->real)
             ((poly:(complex)list->complex->complex) [] (z:complex)))
             ((real_of_num:num->real)1)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly; COMPLEX_NORM_CX]),3;
    ?(m:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (m:real) /\
        (!(z:complex).
             (real_le:real->real->bool)
             ((complex_norm:complex->real) (z:complex))
             (r:real)
             ==> (real_le:real->real->bool)
                 ((complex_norm:complex->real)
                 ((poly:(complex)list->complex->complex) []
                 (z:complex)))
                 (m:real)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&1")),4;
    !(h:complex) (t:(complex)list).
        (?(m:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (m:real) /\
             (!(z:complex).
                  (real_le:real->real->bool)
                  ((complex_norm:complex->real) (z:complex))
                  (r:real)
                  ==> (real_le:real->real->bool)
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (t:(complex)list)
                      (z:complex)))
                      (m:real)))
        ==> (?(m:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (m:real) /\
                 (!(z:complex).
                      (real_le:real->real->bool)
                      ((complex_norm:complex->real) (z:complex))
                      (r:real)
                      ==> (real_le:real->real->bool)
                          ((complex_norm:complex->real)
                          ((poly:(complex)list->complex->complex)
                           ((CONS:complex->(complex)list->(complex)list)
                            (h:complex)
                           (t:(complex)list))
                          (z:complex)))
                          (m:real))) [6]
    proof
      let h be complex;
      let t be (complex)list;
      assume ?(m:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (m:real) /\
                 (!(z:complex).
                      (real_le:real->real->bool)
                      ((complex_norm:complex->real) (z:complex))
                      (r:real)
                      ==> (real_le:real->real->bool)
                          ((complex_norm:complex->real)
                          ((poly:(complex)list->complex->complex)
                           (t:(complex)list)
                          (z:complex)))
                          (m:real)) [7];
      !(m:real).
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real)
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))
                   (m:real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (m:real)
          ==> (?(m:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (m:real) /\
                   (!(z:complex).
                        (real_le:real->real->bool)
                        ((complex_norm:complex->real) (z:complex))
                        (r:real)
                        ==> (real_le:real->real->bool)
                            ((complex_norm:complex->real)
                            ((poly:(complex)list->complex->complex)
                             ((CONS:complex->(complex)list->(complex)list)
                              (h:complex)
                             (t:(complex)list))
                            (z:complex)))
                            (m:real))) [8]
      proof
        let m be real;
        assume !(z:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (z:complex))
                   (r:real)
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       (z:complex)))
                       (m:real) [9];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (m:real) [10];
        !(z:complex).
            (real_le:real->real->bool)
            ((complex_norm:complex->real) (z:complex))
            (r:real)
            ==> (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_add:real->real->real)
                 ((complex_norm:complex->real) (h:complex))
                ((real_abs:real->real)
                ((real_mul:real->real->real) (r:real) (m:real))))) [11]
        proof
          let z be complex;
          (real_le:real->real->bool)
          ((complex_norm:complex->real) (z:complex))
          (r:real)
          ==> (real_le:real->real->bool)
              ((complex_norm:complex->real)
              ((poly:(complex)list->complex->complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))
              (z:complex)))
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_add:real->real->real)
               ((complex_norm:complex->real) (h:complex))
              ((real_abs:real->real)
              ((real_mul:real->real->real) (r:real) (m:real))))) [12]
          proof
            assume (real_le:real->real->bool)
                   ((complex_norm:complex->real) (z:complex))
                   (r:real) [13];
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((complex_norm:complex->real) (z:complex)) /\
            (real_le:real->real->bool)
            ((complex_norm:complex->real) (z:complex))
            (r:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))) /\
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))
            (m:real) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [COMPLEX_NORM_POS]),10,9,13;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((complex_norm:complex->real) (z:complex))
            ((complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))))
            ((real_mul:real->real->real) (r:real) (m:real)) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),10,9,13,14;
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))))
            ((real_mul:real->real->real) (r:real) (m:real)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),10,9,13,15;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((complex_norm:complex->real)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((real_abs:real->real)
            ((real_mul:real->real->real) (r:real) (m:real))))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "y <= z ==> x + y <= &1 + x + abs(z)"))),10,9,13,16;
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))))
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((complex_norm:complex->real)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))))) /\
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((complex_norm:complex->real)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((real_abs:real->real)
            ((real_mul:real->real->real) (r:real) (m:real))))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_TRIANGLE]),10,9,13,17;
            ?(y:real).
                (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_add:complex->complex->complex) (h:complex)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (z:complex)))))
                (y:real) /\
                (real_le:real->real->bool) (y:real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_add:real->real->real)
                 ((complex_norm:complex->real) (h:complex))
                ((real_abs:real->real)
                ((real_mul:real->real->real) (r:real) (m:real))))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_add:real->real->real) ((complex_norm:complex->real) (h:complex))\n((complex_norm:complex->real)\n((complex_mul:complex->complex->complex) (z:complex)\n((poly:(complex)list->complex->complex) (t:(complex)list) (z:complex))))")),10,9,13,18;
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))))
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            ((real_add:real->real->real)
             ((complex_norm:complex->real) (h:complex))
            ((real_abs:real->real)
            ((real_mul:real->real->real) (r:real) (m:real))))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),10,9,13,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [poly]),10,9,13,20;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),10,9,12;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        ((real_add:real->real->real)
         ((complex_norm:complex->real) (h:complex))
        ((real_abs:real->real)
        ((real_mul:real->real->real) (r:real) (m:real))))) /\
        (!(z:complex).
             (real_le:real->real->bool)
             ((complex_norm:complex->real) (z:complex))
             (r:real)
             ==> (real_le:real->real->bool)
                 ((complex_norm:complex->real)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex)))
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_add:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 ((real_abs:real->real)
                 ((real_mul:real->real->real) (r:real) (m:real)))))) [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [REAL_ARITH (parse_term "&0 <= x /\\ &0 <= y ==> &0 < &1 + x + y");
  REAL_ABS_POS;
  COMPLEX_NORM_POS]),10,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_add:real->real->real) ((real_of_num:num->real)1)\n((real_add:real->real->real) ((complex_norm:complex->real) (h:complex))\n((real_abs:real->real) ((real_mul:real->real->real) (r:real) (m:real))))")),10,9,21;
      ?(m:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (m:real) /\
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real)
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   (z:complex)))
                   (m:real)) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (X_CHOOSE_THEN (parse_term "m:real") STRIP_ASSUME_TAC)),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,22;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Offsetting the variable in a polynomial gives another of same degree.     *)
(* ------------------------------------------------------------------------- *)

let POLY_OFFSET_LEMMA = Miz3_inline.prove
 (`!a p. ?b q. (LENGTH q = LENGTH p) /\
               !x. poly (CONS b q) x = (a + x) * poly p x`,
  ("@binding:Complex/fundamental.ml:150:4:POLY_OFFSET_LEMMA:0", {miz|!(a:complex) (p:(complex)list).
    ?(b:complex) (q:(complex)list).
        (LENGTH:(complex)list->num) (q:(complex)list) =
        (LENGTH:(complex)list->num) (p:(complex)list) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (q:(complex)list))
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))) [1]
proof
  let a be complex;
  (LENGTH:(complex)list->num) [] = (LENGTH:(complex)list->num) [] /\
  (!(x:complex).
       (poly:(complex)list->complex->complex)
       [(Cx:real->complex) ((real_of_num:num->real)0)]
       (x:complex) =
       (complex_mul:complex->complex->complex)
       ((complex_add:complex->complex->complex) (a:complex)
       (x:complex))
       ((poly:(complex)list->complex->complex) [] (x:complex))) [2]
    by REWRITE_TAC [poly; LENGTH; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
  ?(q:(complex)list).
      (LENGTH:(complex)list->num) (q:(complex)list) =
      (LENGTH:(complex)list->num) [] /\
      (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list)
            ((Cx:real->complex) ((real_of_num:num->real)0))
           (q:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))
           ((poly:(complex)list->complex->complex) [] (x:complex))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:complex list")),2;
  ?(b:complex) (q:(complex)list).
      (LENGTH:(complex)list->num) (q:(complex)list) =
      (LENGTH:(complex)list->num) [] /\
      (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (b:complex)
           (q:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))
           ((poly:(complex)list->complex->complex) [] (x:complex))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Cx(&0)")),3;
  !(h:complex) (t:(complex)list).
      (?(b:complex) (q:(complex)list).
           (LENGTH:(complex)list->num) (q:(complex)list) =
           (LENGTH:(complex)list->num) (t:(complex)list) /\
           (!(x:complex).
                (poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (b:complex)
                (q:(complex)list))
                (x:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (x:complex))))
      ==> (?(b:complex) (q:(complex)list).
               (LENGTH:(complex)list->num) (q:(complex)list) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (b:complex)
                    (q:(complex)list))
                    (x:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    (x:complex))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    (x:complex)))) [5]
  proof
    let h be complex;
    let t be (complex)list;
    assume ?(b:complex) (q:(complex)list).
               (LENGTH:(complex)list->num) (q:(complex)list) =
               (LENGTH:(complex)list->num) (t:(complex)list) /\
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (b:complex)
                    (q:(complex)list))
                    (x:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    (x:complex))
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    (x:complex))) [6];
    !(b:complex) (q:(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (q:(complex)list))
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (x:complex)))
        ==> (LENGTH:(complex)list->num) (q:(complex)list) =
            (LENGTH:(complex)list->num) (t:(complex)list)
        ==> (?(b:complex) (q:(complex)list).
                 (LENGTH:(complex)list->num) (q:(complex)list) =
                 (LENGTH:(complex)list->num)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list)) /\
                 (!(x:complex).
                      (poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (b:complex)
                      (q:(complex)list))
                      (x:complex) =
                      (complex_mul:complex->complex->complex)
                      ((complex_add:complex->complex->complex)
                       (a:complex)
                      (x:complex))
                      ((poly:(complex)list->complex->complex)
                       ((CONS:complex->(complex)list->(complex)list)
                        (h:complex)
                       (t:(complex)list))
                      (x:complex)))) [7]
    proof
      let b be complex;
      let q be (complex)list;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (b:complex)
                 (q:(complex)list))
                 (x:complex) =
                 (complex_mul:complex->complex->complex)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex))
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (x:complex)) [8];
      assume (LENGTH:(complex)list->num) (q:(complex)list) =
             (LENGTH:(complex)list->num) (t:(complex)list) [9];
      !(x:complex).
          (complex_add:complex->complex->complex)
          ((complex_mul:complex->complex->complex) (a:complex)
          (h:complex))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((complex_add:complex->complex->complex)
           ((complex_add:complex->complex->complex) (b:complex)
           (h:complex))
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (q:(complex)list)
          (x:complex))))) =
          (complex_mul:complex->complex->complex)
          ((complex_add:complex->complex->complex) (a:complex)
          (x:complex))
          ((complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (x:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (x:complex)))) [10]
      proof
        let x be complex;
        (complex_mul:complex->complex->complex) (x:complex)
        ((complex_add:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex)))) =
        (complex_mul:complex->complex->complex) (x:complex)
        ((complex_mul:complex->complex->complex)
         ((complex_add:complex->complex->complex) (a:complex)
         (x:complex))
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex)))
        ==> (complex_add:complex->complex->complex)
            ((complex_mul:complex->complex->complex) (a:complex)
            (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((complex_add:complex->complex->complex)
             ((complex_add:complex->complex->complex) (b:complex)
             (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex))))) =
            (complex_mul:complex->complex->complex)
            ((complex_add:complex->complex->complex) (a:complex)
            (x:complex))
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (x:complex)))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),9,8;
        (complex_add:complex->complex->complex) (b:complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((poly:(complex)list->complex->complex) (q:(complex)list)
        (x:complex))) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (a:complex)
        (x:complex))
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))
        ==> (complex_add:complex->complex->complex)
            ((complex_mul:complex->complex->complex) (a:complex)
            (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((complex_add:complex->complex->complex)
             ((complex_add:complex->complex->complex) (b:complex)
             (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex))))) =
            (complex_mul:complex->complex->complex)
            ((complex_add:complex->complex->complex) (a:complex)
            (x:complex))
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (x:complex)))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (AP_TERM
        (parse_term "(complex_mul:complex->complex->complex) (x:complex)")))),9,8,11;
        (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (b:complex)
        (q:(complex)list))
        (x:complex) =
        (complex_mul:complex->complex->complex)
        ((complex_add:complex->complex->complex) (a:complex)
        (x:complex))
        ((poly:(complex)list->complex->complex) (t:(complex)list)
        (x:complex))
        ==> (complex_add:complex->complex->complex)
            ((complex_mul:complex->complex->complex) (a:complex)
            (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((complex_add:complex->complex->complex)
             ((complex_add:complex->complex->complex) (b:complex)
             (h:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex))))) =
            (complex_mul:complex->complex->complex)
            ((complex_add:complex->complex->complex) (a:complex)
            (x:complex))
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (x:complex)))) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly]),9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "x:complex")))),9,8,13;
      (LENGTH:(complex)list->num)
      ((CONS:complex->(complex)list->(complex)list)
       ((complex_add:complex->complex->complex) (b:complex)
       (h:complex))
      (q:(complex)list)) =
      (LENGTH:(complex)list->num)
      ((CONS:complex->(complex)list->(complex)list) (h:complex)
      (t:(complex)list)) /\
      (!(x:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list)
            ((complex_mul:complex->complex->complex) (a:complex)
            (h:complex))
           ((CONS:complex->(complex)list->(complex)list)
            ((complex_add:complex->complex->complex) (b:complex)
            (h:complex))
           (q:(complex)list)))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))
           ((poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))
           (x:complex))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LENGTH; poly]),9,8,10;
      ?(q:(complex)list).
          (LENGTH:(complex)list->num) (q:(complex)list) =
          (LENGTH:(complex)list->num)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) /\
          (!(x:complex).
               (poly:(complex)list->complex->complex)
               ((CONS:complex->(complex)list->(complex)list)
                ((complex_mul:complex->complex->complex) (a:complex)
                (h:complex))
               (q:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex) (a:complex)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
               (x:complex))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(CONS:complex->(complex)list->(complex)list)\n((complex_add:complex->complex->complex) (b:complex) (h:complex))\n(q:(complex)list)")),9,8,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "(complex_mul:complex->complex->complex) (a:complex) (h:complex)")),9,8,15;
    ?(b:complex) (q:(complex)list).
        (LENGTH:(complex)list->num) (q:(complex)list) =
        (LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (q:(complex)list))
             (x:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))
             ((poly:(complex)list->complex->complex)
              ((CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list))
             (x:complex))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,16;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}));;

let POLY_OFFSET = Miz3_inline.prove
 (`!a p. ?q. (LENGTH q = LENGTH p) /\ !x. poly q x = poly p (a + x)`,
  ("@binding:Complex/fundamental.ml:164:4:POLY_OFFSET:0", {miz|!(a:complex) (p:(complex)list).
    ?(q:(complex)list).
        (LENGTH:(complex)list->num) (q:(complex)list) =
        (LENGTH:(complex)list->num) (p:(complex)list) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (poly:(complex)list->complex->complex) (p:(complex)list)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))) [1]
proof
  let a be complex;
  (LENGTH:(complex)list->num) [] = 0 /\
  (!(x:complex).
       (poly:(complex)list->complex->complex) [] (x:complex) =
       (Cx:real->complex) ((real_of_num:num->real)0)) [2]
    by REWRITE_TAC [poly; LENGTH];
  ?(q:(complex)list).
      (LENGTH:(complex)list->num) (q:(complex)list) = 0 /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:complex list")),2;
  ?(q:(complex)list).
      (LENGTH:(complex)list->num) (q:(complex)list) =
      (LENGTH:(complex)list->num) [] /\
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (poly:(complex)list->complex->complex) []
           ((complex_add:complex->complex->complex) (a:complex)
           (x:complex))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LENGTH; poly]),3;
  !(h:complex) (t:(complex)list).
      (?(q:(complex)list).
           (LENGTH:(complex)list->num) (q:(complex)list) =
           (LENGTH:(complex)list->num) (t:(complex)list) /\
           (!(x:complex).
                (poly:(complex)list->complex->complex)
                (q:(complex)list)
                (x:complex) =
                (poly:(complex)list->complex->complex)
                (t:(complex)list)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))))
      ==> (?(q:(complex)list).
               (LENGTH:(complex)list->num) (q:(complex)list) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (x:complex) =
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    (x:complex)))) [5]
  proof
    let h be complex;
    let t be (complex)list;
    assume ?(q:(complex)list).
               (LENGTH:(complex)list->num) (q:(complex)list) =
               (LENGTH:(complex)list->num) (t:(complex)list) /\
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (x:complex) =
                    (poly:(complex)list->complex->complex)
                    (t:(complex)list)
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    (x:complex))) [6];
    !(p:(complex)list).
        (!(x:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex)) =
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex))
        ==> (LENGTH:(complex)list->num) (t:(complex)list) =
            (LENGTH:(complex)list->num) (p:(complex)list)
        ==> (?(q:(complex)list).
                 (LENGTH:(complex)list->num) (q:(complex)list) =
                 (SUC:num->num)
                 ((LENGTH:(complex)list->num) (t:(complex)list)) /\
                 (!(x:complex).
                      (poly:(complex)list->complex->complex)
                      (q:(complex)list)
                      (x:complex) =
                      (complex_add:complex->complex->complex)
                      (h:complex)
                      ((complex_mul:complex->complex->complex)
                       ((complex_add:complex->complex->complex)
                        (a:complex)
                       (x:complex))
                      ((poly:(complex)list->complex->complex)
                       (t:(complex)list)
                      ((complex_add:complex->complex->complex)
                       (a:complex)
                      (x:complex)))))) [7]
    proof
      let p be (complex)list;
      assume !(x:complex).
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 ((complex_add:complex->complex->complex) (a:complex)
                 (x:complex)) =
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (x:complex) [8];
      assume (LENGTH:(complex)list->num) (t:(complex)list) =
             (LENGTH:(complex)list->num) (p:(complex)list) [9];
      !(b:complex) (r:(complex)list).
          (!(x:complex).
               (complex_mul:complex->complex->complex)
               ((complex_add:complex->complex->complex) (a:complex)
               (x:complex))
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex)) =
               (poly:(complex)list->complex->complex)
               ((CONS:complex->(complex)list->(complex)list)
                (b:complex)
               (r:(complex)list))
               (x:complex))
          ==> (LENGTH:(complex)list->num) (p:(complex)list) =
              (LENGTH:(complex)list->num) (r:(complex)list)
          ==> (?(q:(complex)list).
                   (LENGTH:(complex)list->num) (q:(complex)list) =
                   (SUC:num->num)
                   ((LENGTH:(complex)list->num) (p:(complex)list)) /\
                   (!(x:complex).
                        (poly:(complex)list->complex->complex)
                        (q:(complex)list)
                        (x:complex) =
                        (complex_add:complex->complex->complex)
                        (h:complex)
                        ((complex_mul:complex->complex->complex)
                         ((complex_add:complex->complex->complex)
                          (a:complex)
                         (x:complex))
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (x:complex))))) [10]
      proof
        let b be complex;
        let r be (complex)list;
        assume !(x:complex).
                   (complex_mul:complex->complex->complex)
                   ((complex_add:complex->complex->complex) (a:complex)
                   (x:complex))
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (x:complex)) =
                   (poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (b:complex)
                   (r:(complex)list))
                   (x:complex) [11];
        assume (LENGTH:(complex)list->num) (p:(complex)list) =
               (LENGTH:(complex)list->num) (r:(complex)list) [12];
        !(x:complex).
            (complex_add:complex->complex->complex)
            ((complex_add:complex->complex->complex) (h:complex)
            (b:complex))
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (x:complex))) =
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_add:complex->complex->complex) (b:complex)
            ((complex_mul:complex->complex->complex) (x:complex)
            ((poly:(complex)list->complex->complex) (r:(complex)list)
            (x:complex)))) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMPLE_COMPLEX_ARITH_TAC),9,8,12,11;
        !(x:complex).
            (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list)
             ((complex_add:complex->complex->complex) (h:complex)
             (b:complex))
            (r:(complex)list))
            (x:complex) =
            (complex_add:complex->complex->complex) (h:complex)
            ((poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (b:complex)
             (r:(complex)list))
            (x:complex)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [poly]),9,8,12,11,13;
        (LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list)
         ((complex_add:complex->complex->complex) (h:complex)
         (b:complex))
        (r:(complex)list)) =
        (SUC:num->num) ((LENGTH:(complex)list->num) (p:(complex)list)) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list)
              ((complex_add:complex->complex->complex) (h:complex)
              (b:complex))
             (r:(complex)list))
             (x:complex) =
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
             ((poly:(complex)list->complex->complex) (p:(complex)list)
             (x:complex)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),9,8,12,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(CONS:complex->(complex)list->(complex)list)\n((complex_add:complex->complex->complex) (h:complex) (b:complex))\n(r:(complex)list)")),9,8,12,11,15;
      (?(b:complex) (q:(complex)list).
           (LENGTH:(complex)list->num) (q:(complex)list) =
           (LENGTH:(complex)list->num) (p:(complex)list) /\
           (!(x:complex).
                (poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (b:complex)
                (q:(complex)list))
                (x:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))
                ((poly:(complex)list->complex->complex)
                 (p:(complex)list)
                (x:complex))))
      ==> (?(q:(complex)list).
               (LENGTH:(complex)list->num) (q:(complex)list) =
               (SUC:num->num)
               ((LENGTH:(complex)list->num) (p:(complex)list)) /\
               (!(x:complex).
                    (poly:(complex)list->complex->complex)
                    (q:(complex)list)
                    (x:complex) =
                    (complex_add:complex->complex->complex) (h:complex)
                    ((complex_mul:complex->complex->complex)
                     ((complex_add:complex->complex->complex)
                      (a:complex)
                     (x:complex))
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (x:complex))))) [16] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "b:complex")
     (X_CHOOSE_THEN (parse_term "r: complex list")
        ((o) STRIP_ASSUME_TAC GSYM)))),9,8,10;
      ?(q:(complex)list).
          (LENGTH:(complex)list->num) (q:(complex)list) =
          (SUC:num->num)
          ((LENGTH:(complex)list->num) (p:(complex)list)) /\
          (!(x:complex).
               (poly:(complex)list->complex->complex) (q:(complex)list)
               (x:complex) =
               (complex_add:complex->complex->complex) (h:complex)
               ((complex_mul:complex->complex->complex)
                ((complex_add:complex->complex->complex) (a:complex)
                (x:complex))
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex)))) [17] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "a:complex"; parse_term "p:complex list"]
     POLY_OFFSET_LEMMA)),9,8,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,8,17;
    ?(q:(complex)list).
        (LENGTH:(complex)list->num) (q:(complex)list) =
        (SUC:num->num) ((LENGTH:(complex)list->num) (t:(complex)list)) /\
        (!(x:complex).
             (poly:(complex)list->complex->complex) (q:(complex)list)
             (x:complex) =
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex)
              ((complex_add:complex->complex->complex) (a:complex)
              (x:complex))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             ((complex_add:complex->complex->complex) (a:complex)
             (x:complex))))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  (X_CHOOSE_THEN (parse_term "p:complex list") ((o) STRIP_ASSUME_TAC GSYM))),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; poly]),6,18;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bolzano-Weierstrass type property for closed disc in complex plane.       *)
(* ------------------------------------------------------------------------- *)

let METRIC_BOUND_LEMMA = Miz3_inline.prove
 (`!x y. norm(x - y) <= abs(Re(x) - Re(y)) + abs(Im(x) - Im(y))`,
  ("@binding:Complex/fundamental.ml:180:4:METRIC_BOUND_LEMMA:0", {miz|!(x:complex) (y:complex).
    (real_le:real->real->bool)
    ((complex_norm:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
    ((real_add:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
     ((Re:complex->real) (y:complex))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
    ((Im:complex->real) (y:complex))))) [1]
proof
  let x y be complex;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex)))
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex)))
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
    ((Im:complex->real) (y:complex)))
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex)))
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))))) [2]
    by REWRITE_TAC [REAL_ARITH (parse_term "a + b <= abs a + abs b + &2 * abs c")];
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex)))
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
    ((Im:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_mul:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_ABS_MUL]),2;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex)))
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_mul:real->real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(a + b) * (a + b) = a * a + b * b + &2 * a * b")]),3;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((real_add:real->real->real) ((Re:complex->real) (x:complex))
    ((real_neg:real->real) ((Re:complex->real) (y:complex))))
   ((real_add:real->real->real) ((Re:complex->real) (x:complex))
   ((real_neg:real->real) ((Re:complex->real) (y:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real) ((Im:complex->real) (x:complex))
   ((real_neg:real->real) ((Im:complex->real) (y:complex))))
  ((real_add:real->real->real) ((Im:complex->real) (x:complex))
  ((real_neg:real->real) ((Im:complex->real) (y:complex))))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM real_sub]),4;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_mul:real->real->real)
    ((Re:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
   ((Re:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex))))
  ((real_mul:real->real->real)
   ((Im:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
  ((Im:complex->real)
  ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))))
  ((real_mul:real->real->real)
   ((real_add:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_add; complex_sub; complex_neg; RE; IM]),5;
  (real_le:real->real->bool)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((Re:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
   2)
  ((real_pow:real->num->real)
   ((Im:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
  2))
  ((real_pow:real->num->real)
   ((real_add:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  2) [7]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_POW_2; REAL_LE_ADD; REAL_LE_SQUARE]),6;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((Re:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
   2)
  ((real_pow:real->num->real)
   ((Im:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
  2)))
  ((sqrt:real->real)
  ((real_pow:real->num->real)
   ((real_add:real->real->real)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
    ((Re:complex->real) (y:complex))))
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
   ((Im:complex->real) (y:complex)))))
  2)) [8] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SQRT_MONO_LE),7;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((Re:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
   2)
  ((real_pow:real->num->real)
   ((Im:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
  2)))
  ((real_abs:real->real)
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex)))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM POW_2_SQRT_ABS]),8;
  (real_le:real->real->bool)
  ((sqrt:real->real)
  ((real_add:real->real->real)
   ((real_pow:real->num->real)
    ((Re:complex->real)
    ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
   2)
  ((real_pow:real->num->real)
   ((Im:complex->real)
   ((complex_sub:complex->complex->complex) (x:complex) (y:complex)))
  2)))
  ((real_add:real->real->real)
   ((real_abs:real->real)
   ((real_sub:real->real->real) ((Re:complex->real) (x:complex))
   ((Re:complex->real) (y:complex))))
  ((real_abs:real->real)
  ((real_sub:real->real->real) ((Im:complex->real) (x:complex))
  ((Im:complex->real) (y:complex))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a <= abs(abs x + abs y) ==> a <= abs x + abs y"))),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complex_norm]),10;
|miz}));;

let BOLZANO_WEIERSTRASS_COMPLEX_DISC = Miz3_inline.prove
 (`!s r. (!n. norm(s n) <= r)
         ==> ?f z. subseq f /\
                   !e. &0 < e ==> ?N. !n. n >= N ==> norm(s(f n) - z) < e`,
  ("@binding:Complex/fundamental.ml:194:4:BOLZANO_WEIERSTRASS_COMPLEX_DISC:0", {miz|!(s:num->complex) (r:real).
    (!(n:num).
         (real_le:real->real->bool)
         ((complex_norm:complex->real) ((s:num->complex) (n:num)))
         (r:real))
    ==> (?(f:num->num) (z:complex).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(N:num).
                           !(n:num).
                               (n:num) >= (N:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    (
                                    (s:num->complex)
                                    ((f:num->num) (n:num)))
                                   (z:complex)))
                                   (e:real)))) [1]
proof
  !(r:real) (s:num->complex).
      (!(n:num).
           (real_le:real->real->bool)
           ((complex_norm:complex->real) ((s:num->complex) (n:num)))
           (r:real))
      ==> (?(f:num->num) (z:complex).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(e:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real)
                    ==> (?(N:num).
                             !(n:num).
                                 (n:num) >= (N:num)
                                 ==> (real_lt:real->real->bool)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      (
                                      (s:num->complex)
                                      ((f:num->num) (n:num)))
                                     (z:complex)))
                                     (e:real)))) [2]
  proof
    let r be real;
    let s be num->complex;
    assume !(n:num).
               (real_le:real->real->bool)
               ((complex_norm:complex->real)
               ((s:num->complex) (n:num)))
               (r:real) [3];
    !(f:num->num).
        (subseq:(num->num)->bool) (f:num->num) /\
        (mono:(num->real)->bool)
        (\(n:num).
             ((Re:complex->real) o (s:num->complex))
             ((f:num->num) (n:num)))
        ==> (?(f:num->num) (z:complex).
                 (subseq:(num->num)->bool) (f:num->num) /\
                 (!(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real)
                      ==> (?(N:num).
                               !(n:num).
                                   (n:num) >= (N:num)
                                   ==> (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        (
                                        (s:num->complex)
                                        ((f:num->num) (n:num)))
                                       (z:complex)))
                                       (e:real)))) [4]
    proof
      let f be num->num;
      (mono:(num->real)->bool)
      (\(n:num).
           (Re:complex->real) ((s:num->complex) ((f:num->num) (n:num))))
      ==> (subseq:(num->num)->bool) (f:num->num)
      ==> (?(f:num->num) (z:complex).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(e:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real)
                    ==> (?(N:num).
                             !(n:num).
                                 (n:num) >= (N:num)
                                 ==> (real_lt:real->real->bool)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      ((s:num->complex)
                                      ((f:num->num) (n:num)))
                                     (z:complex)))
                                     (e:real)))) [5]
      proof
        assume (mono:(num->real)->bool)
               (\(n:num).
                    (Re:complex->real)
                    ((s:num->complex) ((f:num->num) (n:num)))) [6];
        assume (subseq:(num->num)->bool) (f:num->num) [7];
        !(g:num->num).
            (subseq:(num->num)->bool) (g:num->num) /\
            (mono:(num->real)->bool)
            (\(n:num).
                 ((Im:complex->real) o (s:num->complex) o (f:num->num))
                 ((g:num->num) (n:num)))
            ==> (?(f:num->num) (z:complex).
                     (subseq:(num->num)->bool) (f:num->num) /\
                     (!(e:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (e:real)
                          ==> (?(N:num).
                                   !(n:num).
                                       (n:num) >= (N:num)
                                       ==> (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((complex_sub:complex->complex->complex)
                                            (
                                            (s:num->complex)
                                            ((f:num->num) (n:num)))
                                           (z:complex)))
                                           (e:real)))) [8]
        proof
          let g be num->num;
          (mono:(num->real)->bool)
          (\(n:num).
               (Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
          ==> (subseq:(num->num)->bool) (g:num->num)
          ==> (?(f:num->num) (z:complex).
                   (subseq:(num->num)->bool) (f:num->num) /\
                   (!(e:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (e:real)
                        ==> (?(N:num).
                                 !(n:num).
                                     (n:num) >= (N:num)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((s:num->complex)
                                          ((f:num->num) (n:num)))
                                         (z:complex)))
                                         (e:real)))) [9]
          proof
            assume (mono:(num->real)->bool)
                   (\(n:num).
                        (Im:complex->real)
                        ((s:num->complex)
                        ((f:num->num) ((g:num->num) (n:num))))) [10];
            assume (subseq:(num->num)->bool) (g:num->num) [11];
            !(n:num).
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((Re:complex->real)
                ((s:num->complex) ((f:num->num) (n:num)))))
                ((real_add:real->real->real) (r:real)
                ((real_of_num:num->real)1)) [12]
            proof
              let n be num;
              (real_le:real->real->bool)
              ((real_pow:real->num->real)
               ((Re:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex) ((f:num->num) (n:num))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2)) [13]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_LE_ADDR; REAL_LE_ADDL]),3,7,6,11,10;
              (real_le:real->real->bool)
              ((sqrt:real->real)
              ((real_pow:real->num->real)
               ((Re:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2))
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex) ((f:num->num) (n:num))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2))) [14]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SQRT_MONO_LE),3,7,6,11,10,13;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((Re:complex->real)
              ((s:num->complex) ((f:num->num) (n:num)))))
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex) ((f:num->num) (n:num))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2))) [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM POW_2_SQRT_ABS]),3,7,6,11,10,14;
              (real_le:real->real->bool)
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex) ((f:num->num) (n:num))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) (n:num))))
              2)))
              (r:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((Re:complex->real)
                  ((s:num->complex) ((f:num->num) (n:num)))))
                  ((real_add:real->real->real) (r:real)
                  ((real_of_num:num->real)1)) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> b <= r ==> a < r + &1"))),3,7,6,11,10,15;
              (real_le:real->real->bool)
              ((complex_norm:complex->real)
              ((s:num->complex) ((f:num->num) (n:num))))
              (r:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((Re:complex->real)
                  ((s:num->complex) ((f:num->num) (n:num)))))
                  ((real_add:real->real->real) (r:real)
                  ((real_of_num:num->real)1)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_norm]),3,7,6,11,10,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W (fun (_, w) -> FIRST_ASSUM ((o) MP_TAC (SPEC (funpow 3 rand (lhand w)))))),3,7,6,11,10,17;
            0 >= 0 /\
            (!(n:num).
                 (n:num) >= 0
                 ==> (real_lt:real->real->bool)
                     ((mdist:(real)metric->real#real->real)
                      (mr1:(real)metric)
                     ((Re:complex->real)
                      ((s:num->complex) ((f:num->num) (n:num))),
                      (real_of_num:num->real)0))
                     ((real_add:real->real->real) (r:real)
                     ((real_of_num:num->real)1))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GE; LE_0; MR1_DEF; REAL_SUB_LZERO; REAL_ABS_NEG]),3,7,6,11,10,12;
            ?(k:real) (x:real) (N:num).
                (N:num) >= (N:num) /\
                (!(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((mdist:(real)metric->real#real->real)
                          (mr1:(real)metric)
                         ((Re:complex->real)
                          ((s:num->complex) ((f:num->num) (n:num))),
                          (x:real)))
                         (k:real)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "r + &1"; parse_term "&0"; parse_term "0"]),3,7,6,11,10,18;
            (bounded:(real)metric#(num->num->bool)->(num->real)->bool)
            ((mr1:(real)metric),((>=):num->num->bool))
            (\(n:num).
                 (Re:complex->real)
                 ((s:num->complex) ((f:num->num) (n:num)))) /\
            (mono:(num->real)->bool)
            (\(n:num).
                 (Re:complex->real)
                 ((s:num->complex) ((f:num->num) (n:num)))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [bounded]),3,7,6,11,10,19;
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Re:complex->real)
                 ((s:num->complex) ((f:num->num) (n:num)))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_BCONV),3,7,6,11,10,20;
            !(n:num).
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((Im:complex->real)
                ((s:num->complex)
                ((f:num->num) ((g:num->num) (n:num))))))
                ((real_add:real->real->real) (r:real)
                ((real_of_num:num->real)1)) [22]
            proof
              let n be num;
              (real_le:real->real->bool)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex)
                ((f:num->num) ((g:num->num) (n:num)))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2)) [23]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_LE_ADDR; REAL_LE_ADDL]),3,7,6,11,10;
              (real_le:real->real->bool)
              ((sqrt:real->real)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2))
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex)
                ((f:num->num) ((g:num->num) (n:num)))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SQRT_MONO_LE),3,7,6,11,10,23;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((Im:complex->real)
              ((s:num->complex) ((f:num->num) ((g:num->num) (n:num))))))
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex)
                ((f:num->num) ((g:num->num) (n:num)))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2))) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM POW_2_SQRT_ABS]),3,7,6,11,10,24;
              (real_le:real->real->bool)
              ((sqrt:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real)
                ((Re:complex->real)
                ((s:num->complex)
                ((f:num->num) ((g:num->num) (n:num)))))
               2)
              ((real_pow:real->num->real)
               ((Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              2)))
              (r:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((Im:complex->real)
                  ((s:num->complex)
                  ((f:num->num) ((g:num->num) (n:num))))))
                  ((real_add:real->real->real) (r:real)
                  ((real_of_num:num->real)1)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> b <= r ==> a < r + &1"))),3,7,6,11,10,25;
              (real_le:real->real->bool)
              ((complex_norm:complex->real)
              ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
              (r:real)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((Im:complex->real)
                  ((s:num->complex)
                  ((f:num->num) ((g:num->num) (n:num))))))
                  ((real_add:real->real->real) (r:real)
                  ((real_of_num:num->real)1)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_norm]),3,7,6,11,10,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (W (fun (_, w) -> FIRST_ASSUM ((o) MP_TAC (SPEC (funpow 3 rand (lhand w)))))),3,7,6,11,10,27;
            0 >= 0 /\
            (!(n:num).
                 (n:num) >= 0
                 ==> (real_lt:real->real->bool)
                     ((mdist:(real)metric->real#real->real)
                      (mr1:(real)metric)
                     ((Im:complex->real)
                      ((s:num->complex)
                      ((f:num->num) ((g:num->num) (n:num)))),
                      (real_of_num:num->real)0))
                     ((real_add:real->real->real) (r:real)
                     ((real_of_num:num->real)1))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GE; LE_0; MR1_DEF; REAL_SUB_LZERO; REAL_ABS_NEG]),3,7,6,11,10,22;
            ?(k:real) (x:real) (N:num).
                (N:num) >= (N:num) /\
                (!(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((mdist:(real)metric->real#real->real)
                          (mr1:(real)metric)
                         ((Im:complex->real)
                          ((s:num->complex)
                          ((f:num->num) ((g:num->num) (n:num)))),
                          (x:real)))
                         (k:real)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "r + &1"; parse_term "&0"; parse_term "0"]),3,7,6,11,10,28;
            (bounded:(real)metric#(num->num->bool)->(num->real)->bool)
            ((mr1:(real)metric),((>=):num->num->bool))
            (\(n:num).
                 (Im:complex->real)
                 ((s:num->complex)
                 ((f:num->num) ((g:num->num) (n:num))))) /\
            (mono:(num->real)->bool)
            (\(n:num).
                 (Im:complex->real)
                 ((s:num->complex)
                 ((f:num->num) ((g:num->num) (n:num))))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [bounded]),3,7,6,11,10,29;
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Im:complex->real)
                 ((s:num->complex)
                 ((f:num->num) ((g:num->num) (n:num))))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_BCONV),3,7,6,11,10,30;
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Re:complex->real)
                 ((s:num->complex) ((f:num->num) (n:num)))) /\
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Im:complex->real)
                 ((s:num->complex)
                 ((f:num->num) ((g:num->num) (n:num))))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,6,11,10,21,31;
            !(y:real) (x:real).
                (!(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real)
                     ==> (?(N:num).
                              !(n:num).
                                  (N:num) <= (n:num)
                                  ==> (real_lt:real->real->bool)
                                      ((real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((Im:complex->real)
                                       ((s:num->complex)
                                       ((f:num->num)
                                       ((g:num->num) (n:num)))))
                                      (y:real)))
                                      (e:real)))
                ==> (!(e:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (e:real)
                         ==> (?(N:num).
                                  !(n:num).
                                      (N:num) <= (n:num)
                                      ==> (real_lt:real->real->bool)
                                          ((real_abs:real->real)
                                          ((real_sub:real->real->real)
                                           ((Re:complex->real)
                                           ((s:num->complex)
                                           ((f:num->num) (n:num))))
                                          (x:real)))
                                          (e:real)))
                ==> (?(z:complex).
                         (subseq:(num->num)->bool)
                         ((f:num->num) o (g:num->num)) /\
                         (!(e:real).
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (e:real)
                              ==> (?(N:num).
                                       !(n:num).
                                           (N:num) <= (n:num)
                                           ==> (real_lt:real->real->bool)
                                               ((complex_norm:complex->real)
                                               ((complex_sub:complex->complex->complex)
                                                (
                                                (s:num->complex)
                                                (
                                                ((f:num->num) o
                                                (g:num->num))
                                                (n:num)))
                                               (z:complex)))
                                               (e:real)))) [33]
            proof
              let y x be real;
              assume !(e:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (e:real)
                         ==> (?(N:num).
                                  !(n:num).
                                      (N:num) <= (n:num)
                                      ==> (real_lt:real->real->bool)
                                          ((real_abs:real->real)
                                          ((real_sub:real->real->real)
                                           ((Im:complex->real)
                                           ((s:num->complex)
                                           ((f:num->num)
                                           ((g:num->num) (n:num)))))
                                          (y:real)))
                                          (e:real)) [34];
              assume !(e:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (e:real)
                         ==> (?(N:num).
                                  !(n:num).
                                      (N:num) <= (n:num)
                                      ==> (real_lt:real->real->bool)
                                          ((real_abs:real->real)
                                          ((real_sub:real->real->real)
                                           ((Re:complex->real)
                                           ((s:num->complex)
                                           ((f:num->num) (n:num))))
                                          (x:real)))
                                          (e:real)) [35];
              (!(m:num) (n:num).
                   (m:num) < (n:num)
                   ==> (g:num->num) (m:num) < (g:num->num) (n:num))
              ==> (!(m:num) (n:num).
                       (m:num) < (n:num)
                       ==> (f:num->num) (m:num) < (f:num->num) (n:num))
              ==> (!(m:num) (n:num).
                       (m:num) < (n:num)
                       ==> (f:num->num) ((g:num->num) (m:num)) <
                           (f:num->num) ((g:num->num) (n:num))) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),3,6,10,35,34;
              (subseq:(num->num)->bool) (g:num->num)
              ==> (subseq:(num->num)->bool) (f:num->num)
              ==> (subseq:(num->num)->bool)
                  ((f:num->num) o (g:num->num)) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [subseq; o_THM]),3,6,10,35,34,36;
              (subseq:(num->num)->bool) ((f:num->num) o (g:num->num)) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "subseq f"; parse_term "subseq g"]),3,7,6,11,10,35,34,37;
              !(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    (((f:num->num) o (g:num->num))
                                    (n:num)))
                                   ((complex:real#real->complex)
                                   ((x:real),(y:real)))))
                                   (e:real)) [39]
              proof
                let e be real;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real)
                ==> (?(N:num).
                         !(n:num).
                             (N:num) <= (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((complex_norm:complex->real)
                                 ((complex_sub:complex->complex->complex)
                                  ((s:num->complex)
                                  (((f:num->num) o (g:num->num))
                                  (n:num)))
                                 ((complex:real#real->complex)
                                 ((x:real),(y:real)))))
                                 (e:real)) [40]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (e:real) [41];
                  !(N2:num).
                      (!(n:num).
                           (N2:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((Im:complex->real)
                                ((s:num->complex)
                                ((f:num->num) ((g:num->num) (n:num)))))
                               (y:real)))
                               ((real_div:real->real->real) (e:real)
                               ((real_of_num:num->real)2)))
                      ==> (?(N:num).
                               !(n:num).
                                   (N:num) <= (n:num)
                                   ==> (real_lt:real->real->bool)
                                       ((real_abs:real->real)
                                       ((real_sub:real->real->real)
                                        ((Re:complex->real)
                                        ((s:num->complex)
                                        ((f:num->num) (n:num))))
                                       (x:real)))
                                       ((real_div:real->real->real)
                                        (e:real)
                                       ((real_of_num:num->real)2)))
                      ==> (?(N:num).
                               !(n:num).
                                   (N:num) <= (n:num)
                                   ==> (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        ((s:num->complex)
                                        (((f:num->num) o (g:num->num))
                                        (n:num)))
                                       ((complex:real#real->complex)
                                       ((x:real),(y:real)))))
                                       (e:real)) [42]
                  proof
                    let N2 be num;
                    assume !(n:num).
                               (N2:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    ((Im:complex->real)
                                    ((s:num->complex)
                                    ((f:num->num)
                                    ((g:num->num) (n:num)))))
                                   (y:real)))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)2)) [43];
                    !(N1:num).
                        (!(n:num).
                             (N1:num) <= (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((Re:complex->real)
                                  ((s:num->complex)
                                  ((f:num->num) (n:num))))
                                 (x:real)))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)2)))
                        ==> (?(N:num).
                                 !(n:num).
                                     (N:num) <= (n:num)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((s:num->complex)
                                          (((f:num->num) o
                                            (g:num->num))
                                          (n:num)))
                                         ((complex:real#real->complex)
                                         ((x:real),(y:real)))))
                                         (e:real)) [44]
                    proof
                      let N1 be num;
                      assume !(n:num).
                                 (N1:num) <= (n:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((Re:complex->real)
                                      ((s:num->complex)
                                      ((f:num->num) (n:num))))
                                     (x:real)))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)2)) [45];
                      !(n:num).
                          (N1:num) + (N2:num) <= (n:num)
                          ==> (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               ((s:num->complex)
                               (((f:num->num) o (g:num->num)) (n:num)))
                              ((complex:real#real->complex)
                              ((x:real),(y:real)))))
                              (e:real) [46]
                      proof
                        let n be num;
                        (N1:num) + (N2:num) <= (n:num)
                        ==> (real_lt:real->real->bool)
                            ((complex_norm:complex->real)
                            ((complex_sub:complex->complex->complex)
                             ((s:num->complex)
                             (((f:num->num) o (g:num->num)) (n:num)))
                            ((complex:real#real->complex)
                            ((x:real),(y:real)))))
                            (e:real) [47]
                        proof
                          assume (N1:num) + (N2:num) <= (n:num) [48];
                          (N1:num) <= (g:num->num) (n:num) [49]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_ADD; SEQ_SUBLE; LE_TRANS; ADD_SYM]),3,7,6,11,10,41,43,45,48;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Re:complex->real)
                           ((s:num->complex)
                           ((f:num->num) ((g:num->num) (n:num)))))
                          (x:real)))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,7,6,11,10,41,43,45,48,49;
                          (N2:num) <= (n:num) [51]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_ADD; SEQ_SUBLE; LE_TRANS; ADD_SYM]),3,7,6,11,10,41,43,45,48;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Im:complex->real)
                           ((s:num->complex)
                           ((f:num->num) ((g:num->num) (n:num)))))
                          (y:real)))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,7,6,11,10,41,43,45,48,51;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Re:complex->real)
                           ((s:num->complex)
                           ((f:num->num) ((g:num->num) (n:num)))))
                          (x:real)))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Im:complex->real)
                           ((s:num->complex)
                           ((f:num->num) ((g:num->num) (n:num)))))
                          (y:real)))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) [53]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,6,11,10,41,43,45,48,50,52;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Re:complex->real)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num))))
                          ((Re:complex->real)
                          ((complex:real#real->complex)
                          ((x:real),(y:real))))))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Im:complex->real)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num))))
                          ((Im:complex->real)
                          ((complex:real#real->complex)
                          ((x:real),(y:real))))))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)) [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; RE; IM]),3,7,6,11,10,41,43,45,48,53;
                          (real_le:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_sub:complex->complex->complex)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num)))
                          ((complex:real#real->complex)
                          ((x:real),(y:real)))))
                          ((real_add:real->real->real)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((Re:complex->real)
                            ((s:num->complex)
                            (((f:num->num) o (g:num->num)) (n:num))))
                           ((Re:complex->real)
                           ((complex:real#real->complex)
                           ((x:real),(y:real))))))
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((Im:complex->real)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num))))
                          ((Im:complex->real)
                          ((complex:real#real->complex)
                          ((x:real),(y:real)))))))
                          ==> (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               ((s:num->complex)
                               (((f:num->num) o (g:num->num)) (n:num)))
                              ((complex:real#real->complex)
                              ((x:real),(y:real)))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_div:real->real->real) (e:real)
                              ((real_of_num:num->real)2))) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a < c /\\ b < c ==> x <= a + b ==> x < &2 * c"))),3,7,6,11,10,41,43,45,48,54;
                          (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_sub:complex->complex->complex)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num)))
                          ((complex:real#real->complex)
                          ((x:real),(y:real)))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2))) [56]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH lhand METRIC_BOUND_LEMMA)) lhand) snd)),3,7,6,11,10,41,43,45,48,55;
                          (real_le:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)))
                          (e:real) [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH; REAL_LE_REFL]),3,7,6,11,10,41,43,45,48;
                          (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_sub:complex->complex->complex)
                           ((s:num->complex)
                           (((f:num->num) o (g:num->num)) (n:num)))
                          ((complex:real#real->complex)
                          ((x:real),(y:real)))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2))) /\
                          (real_le:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)2)))
                          (e:real) [58]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,6,11,10,41,43,45,48,56,57;
                          ?(y':real).
                              (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               ((s:num->complex)
                               (((f:num->num) o (g:num->num)) (n:num)))
                              ((complex:real#real->complex)
                              ((x:real),(y:real)))))
                              (y':real) /\
                              (real_le:real->real->bool) (y':real)
                              (e:real) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 * e / &2")),3,7,6,11,10,41,43,45,48,58;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),3,7,6,11,10,41,43,45,48,59;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,7,6,11,10,41,43,45,47;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N1 + N2:num")),3,7,6,11,10,41,43,45,46;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N1:num"))),3,7,6,11,10,41,43,44;
                  (?(N:num).
                       !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((Im:complex->real)
                                ((s:num->complex)
                                ((f:num->num) ((g:num->num) (n:num)))))
                               (y:real)))
                               ((real_div:real->real->real) (e:real)
                               ((real_of_num:num->real)2)))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    ((Re:complex->real)
                                    ((s:num->complex)
                                    ((f:num->num) (n:num))))
                                   (x:real)))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)2)))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    (((f:num->num) o (g:num->num))
                                    (n:num)))
                                   ((complex:real#real->complex)
                                   ((x:real),(y:real)))))
                                   (e:real)) [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N2:num"))),3,7,6,11,10,41,42;
                  ((real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_div:real->real->real) (e:real)
                   ((real_of_num:num->real)2))
                   ==> (?(N:num).
                            !(n:num).
                                (N:num) <= (n:num)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((Im:complex->real)
                                     ((s:num->complex)
                                     ((f:num->num)
                                     ((g:num->num) (n:num)))))
                                    (y:real)))
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)2))))
                  ==> ((real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_div:real->real->real) (e:real)
                       ((real_of_num:num->real)2))
                       ==> (?(N:num).
                                !(n:num).
                                    (N:num) <= (n:num)
                                    ==> (real_lt:real->real->bool)
                                        ((real_abs:real->real)
                                        ((real_sub:real->real->real)
                                         ((Re:complex->real)
                                         ((s:num->complex)
                                         ((f:num->num) (n:num))))
                                        (x:real)))
                                        ((real_div:real->real->real)
                                         (e:real)
                                        ((real_of_num:num->real)2))))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    (((f:num->num) o (g:num->num))
                                    (n:num)))
                                   ((complex:real#real->complex)
                                   ((x:real),(y:real)))))
                                   (e:real)) [61]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),3,7,6,11,10,41,60;
                  ((real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_div:real->real->real) (e:real)
                   ((real_of_num:num->real)2))
                   ==> (?(N:num).
                            !(n:num).
                                (N:num) <= (n:num)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((Re:complex->real)
                                     ((s:num->complex)
                                     ((f:num->num) (n:num))))
                                    (x:real)))
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)2))))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    (((f:num->num) o (g:num->num))
                                    (n:num)))
                                   ((complex:real#real->complex)
                                   ((x:real),(y:real)))))
                                   (e:real)) [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e / &2")))),3,7,6,11,10,34,41,61;
                  (!(e:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (e:real)
                       ==> (?(N:num).
                                !(n:num).
                                    (N:num) <= (n:num)
                                    ==> (real_lt:real->real->bool)
                                        ((real_abs:real->real)
                                        ((real_sub:real->real->real)
                                         ((Re:complex->real)
                                         ((s:num->complex)
                                         ((f:num->num) (n:num))))
                                        (x:real)))
                                        (e:real)))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    (((f:num->num) o (g:num->num))
                                    (n:num)))
                                   ((complex:real#real->complex)
                                   ((x:real),(y:real)))))
                                   (e:real)) [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &2")))),3,7,6,11,10,34,41,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!e. &0 < e\n        ==> (?N. !n. N <= n ==> abs(Re(s ((f:num->num) n)) - x) < e)")),3,7,6,11,10,35,34,41,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,7,6,11,10,35,34,40;
              (subseq:(num->num)->bool) ((f:num->num) o (g:num->num)) /\
              (!(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(N:num).
                            !(n:num).
                                (N:num) <= (n:num)
                                ==> (real_lt:real->real->bool)
                                    ((complex_norm:complex->real)
                                    ((complex_sub:complex->complex->complex)
                                     ((s:num->complex)
                                     (((f:num->num) o (g:num->num))
                                     (n:num)))
                                    ((complex:real#real->complex)
                                    ((x:real),(y:real)))))
                                    (e:real))) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,6,11,10,35,34,38,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "complex(x,y)")),3,7,6,11,10,35,34,64;
            (?(l:real).
                 !(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real)
                     ==> (?(N:num).
                              !(n:num).
                                  (N:num) <= (n:num)
                                  ==> (real_lt:real->real->bool)
                                      ((real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((Re:complex->real)
                                       ((s:num->complex)
                                       ((f:num->num) (n:num))))
                                      (l:real)))
                                      (e:real))) /\
            (?(l:real).
                 !(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real)
                     ==> (?(N:num).
                              !(n:num).
                                  (N:num) <= (n:num)
                                  ==> (real_lt:real->real->bool)
                                      ((real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((Im:complex->real)
                                       ((s:num->complex)
                                       ((f:num->num)
                                       ((g:num->num) (n:num)))))
                                      (l:real)))
                                      (e:real)))
            ==> (?(z:complex).
                     (subseq:(num->num)->bool)
                     ((f:num->num) o (g:num->num)) /\
                     (!(e:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (e:real)
                          ==> (?(N:num).
                                   !(n:num).
                                       (N:num) <= (n:num)
                                       ==> (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((complex_sub:complex->complex->complex)
                                            ((s:num->complex)
                                            (((f:num->num) o
                                              (g:num->num))
                                            (n:num)))
                                           (z:complex)))
                                           (e:real)))) [65] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "x:real"))
     (X_CHOOSE_TAC (parse_term "y:real")))),3,7,6,11,10,33;
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Re:complex->real)
                 ((s:num->complex) ((f:num->num) (n:num)))) /\
            (convergent:(num->real)->bool)
            (\(n:num).
                 (Im:complex->real)
                 ((s:num->complex)
                 ((f:num->num) ((g:num->num) (n:num)))))
            ==> (?(z:complex).
                     (subseq:(num->num)->bool)
                     ((f:num->num) o (g:num->num)) /\
                     (!(e:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (e:real)
                          ==> (?(N:num).
                                   !(n:num).
                                       (n:num) >= (N:num)
                                       ==> (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((complex_sub:complex->complex->complex)
                                            ((s:num->complex)
                                            (((f:num->num) o
                                              (g:num->num))
                                            (n:num)))
                                           (z:complex)))
                                           (e:real)))) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [convergent; SEQ; GE]),3,7,6,11,10,65;
            ?(z:complex).
                (subseq:(num->num)->bool) ((f:num->num) o (g:num->num)) /\
                (!(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real)
                     ==> (?(N:num).
                              !(n:num).
                                  (n:num) >= (N:num)
                                  ==> (real_lt:real->real->bool)
                                      ((complex_norm:complex->real)
                                      ((complex_sub:complex->complex->complex)
                                       ((s:num->complex)
                                       (((f:num->num) o (g:num->num))
                                       (n:num)))
                                      (z:complex)))
                                      (e:real))) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "convergent (\\n. Re(s(f n :num))) /\\\n                convergent (\\n. Im(s((f:num->num)(g n))))")
  MP_TAC),3,7,6,11,10,32,66;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(f:num->num) o (g:num->num)")),3,7,6,11,10,67;
          (subseq:(num->num)->bool) (g:num->num) /\
          (mono:(num->real)->bool)
          (\(n:num).
               (Im:complex->real)
               ((s:num->complex) ((f:num->num) ((g:num->num) (n:num)))))
          ==> (?(f:num->num) (z:complex).
                   (subseq:(num->num)->bool) (f:num->num) /\
                   (!(e:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (e:real)
                        ==> (?(N:num).
                                 !(n:num).
                                     (n:num) >= (N:num)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((s:num->complex)
                                          ((f:num->num) (n:num)))
                                         (z:complex)))
                                         (e:real)))) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,7,6,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_THM]),3,7,6,68;
        (?(f':num->num).
             (subseq:(num->num)->bool) (f':num->num) /\
             (mono:(num->real)->bool)
             (\(n:num).
                  ((Im:complex->real) o
                   (s:num->complex) o
                   (f:num->num))
                  ((f':num->num) (n:num))))
        ==> (?(f:num->num) (z:complex).
                 (subseq:(num->num)->bool) (f:num->num) /\
                 (!(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real)
                      ==> (?(N:num).
                               !(n:num).
                                   (n:num) >= (N:num)
                                   ==> (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        ((s:num->complex)
                                        ((f:num->num) (n:num)))
                                       (z:complex)))
                                       (e:real)))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num->num") MP_TAC)),3,7,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "Im o (s:num->complex) o (f:num->num)") SEQ_MONOSUB)),3,7,6,69;
      (subseq:(num->num)->bool) (f:num->num) /\
      (mono:(num->real)->bool)
      (\(n:num).
           (Re:complex->real) ((s:num->complex) ((f:num->num) (n:num))))
      ==> (?(f:num->num) (z:complex).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(e:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real)
                    ==> (?(N:num).
                             !(n:num).
                                 (n:num) >= (N:num)
                                 ==> (real_lt:real->real->bool)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      ((s:num->complex)
                                      ((f:num->num) (n:num)))
                                     (z:complex)))
                                     (e:real)))) [70]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_THM]),3,70;
    (?(f:num->num).
         (subseq:(num->num)->bool) (f:num->num) /\
         (mono:(num->real)->bool)
         (\(n:num).
              ((Re:complex->real) o (s:num->complex))
              ((f:num->num) (n:num))))
    ==> (?(f:num->num) (z:complex).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real)
                  ==> (?(N:num).
                           !(n:num).
                               (n:num) >= (N:num)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((s:num->complex)
                                    ((f:num->num) (n:num)))
                                   (z:complex)))
                                   (e:real)))) [71]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:num->num") MP_TAC)),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "Re o (s:num->complex)") SEQ_MONOSUB)),3,71;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Polynomial is continuous.                                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_CONT = Miz3_inline.prove
 (`!p z e. &0 < e
           ==> ?d. &0 < d /\ !w. &0 < norm(w - z) /\ norm(w - z) < d
                   ==> norm(poly p w - poly p z) < e`,
  ("@binding:Complex/fundamental.ml:249:4:POLY_CONT:0", {miz|!(p:(complex)list) (z:complex) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(w:complex).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex))) /\
                  (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex))
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex))))
                      (e:real))) [1]
proof
  let p be (complex)list;
  let z be complex;
  let e be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [2];
  !(q:(complex)list).
      (!(x:complex).
           (poly:(complex)list->complex->complex) (q:(complex)list)
           (x:complex) =
           (poly:(complex)list->complex->complex) (p:(complex)list)
           ((complex_add:complex->complex->complex) (z:complex)
           (x:complex)))
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(w:complex).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((complex_norm:complex->real)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex))) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex)))
                    (d:real)
                    ==> (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((complex_sub:complex->complex->complex)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (w:complex))
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex))))
                        (e:real))) [3]
  proof
    let q be (complex)list;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
    (!(w:complex).
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((complex_norm:complex->real)
         ((complex_sub:complex->complex->complex) (w:complex)
         (z:complex))) /\
         (real_lt:real->real->bool)
         ((complex_norm:complex->real)
         ((complex_sub:complex->complex->complex) (w:complex)
         (z:complex)))
         (e:real)
         ==> (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)0))
             ((Cx:real->complex) ((real_of_num:num->real)0))))
             (e:real)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_SUB_REFL; COMPLEX_NORM_CX; REAL_ABS_NUM]),2;
    ?(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(w:complex).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex))) /\
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex)
                  ((Cx:real->complex) ((real_of_num:num->real)0))
                 ((Cx:real->complex) ((real_of_num:num->real)0))))
                 (e:real)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "e:real")),2,4;
    ?(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(w:complex).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex))) /\
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex)
                  ((poly:(complex)list->complex->complex) []
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                 ((poly:(complex)list->complex->complex) []
                 ((Cx:real->complex) ((real_of_num:num->real)0)))))
                 (e:real)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly]),2,5;
    !(h:complex) (t:(complex)list).
        (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(w:complex).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex))) /\
                  (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       ((complex_sub:complex->complex->complex)
                        (w:complex)
                       (z:complex)))
                      ((poly:(complex)list->complex->complex)
                       (t:(complex)list)
                      ((Cx:real->complex) ((real_of_num:num->real)0)))))
                      (e:real)))
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(w:complex).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex))) /\
                      (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_sub:complex->complex->complex)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list))
                           ((complex_sub:complex->complex->complex)
                            (w:complex)
                           (z:complex)))
                          ((poly:(complex)list->complex->complex)
                           ((CONS:complex->(complex)list->(complex)list)
                            (h:complex)
                           (t:(complex)list))
                          ((Cx:real->complex)
                          ((real_of_num:num->real)0)))))
                          (e:real))) [7]
    proof
      let h be complex;
      let t be (complex)list;
      assume ?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
             (!(w:complex).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex))) /\
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)0)))))
                 (e:real)) [8];
      !(m:real).
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               ((real_of_num:num->real)1)
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))
                   (m:real))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (m:real)
          ==> (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(w:complex).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((complex_norm:complex->real)
                        ((complex_sub:complex->complex->complex)
                         (w:complex)
                        (z:complex))) /\
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((complex_sub:complex->complex->complex)
                         (w:complex)
                        (z:complex)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((complex_norm:complex->real)
                            ((complex_mul:complex->complex->complex)
                             ((complex_sub:complex->complex->complex)
                              (w:complex)
                             (z:complex))
                            ((poly:(complex)list->complex->complex)
                             (t:(complex)list)
                            ((complex_sub:complex->complex->complex)
                             (w:complex)
                            (z:complex)))))
                            (e:real))) [9]
      proof
        let m be real;
        assume !(z:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (z:complex))
                   ((real_of_num:num->real)1)
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       (z:complex)))
                       (m:real) [10];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (m:real) [11];
        !(d:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (real_lt:real->real->bool) (d:real)
            ((real_of_num:num->real)1) /\
            (real_lt:real->real->bool) (d:real)
            ((real_div:real->real->real) (e:real) (m:real))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (!(w:complex).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex))) /\
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex)))
                     (d:real)
                     ==> (real_lt:real->real->bool)
                         ((complex_norm:complex->real)
                         ((complex_mul:complex->complex->complex)
                          ((complex_sub:complex->complex->complex)
                           (w:complex)
                          (z:complex))
                         ((poly:(complex)list->complex->complex)
                          (t:(complex)list)
                         ((complex_sub:complex->complex->complex)
                          (w:complex)
                         (z:complex)))))
                         (e:real)) [12]
        proof
          let d be real;
          (real_lt:real->real->bool) (d:real)
          ((real_div:real->real->real) (e:real) (m:real))
          ==> (real_lt:real->real->bool) (d:real)
              ((real_of_num:num->real)1)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (d:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (d:real) /\
              (!(w:complex).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((complex_norm:complex->real)
                   ((complex_sub:complex->complex->complex) (w:complex)
                   (z:complex))) /\
                   (real_lt:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_sub:complex->complex->complex) (w:complex)
                   (z:complex)))
                   (d:real)
                   ==> (real_lt:real->real->bool)
                       ((complex_norm:complex->real)
                       ((complex_mul:complex->complex->complex)
                        ((complex_sub:complex->complex->complex)
                         (w:complex)
                        (z:complex))
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       ((complex_sub:complex->complex->complex)
                        (w:complex)
                       (z:complex)))))
                       (e:real)) [13]
          proof
            assume (real_lt:real->real->bool) (d:real)
                   ((real_div:real->real->real) (e:real) (m:real)) [14];
            assume (real_lt:real->real->bool) (d:real)
                   ((real_of_num:num->real)1) [15];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) [16];
            !(w:complex).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex))) /\
                (real_lt:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))
                (d:real)
                ==> (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((complex_mul:complex->complex->complex)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex))
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex)))))
                    (e:real) [17]
            proof
              let w be complex;
              (real_lt:real->real->bool)
              ((complex_norm:complex->real)
              ((complex_sub:complex->complex->complex) (w:complex)
              (z:complex)))
              (d:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
              ==> (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_mul:complex->complex->complex)
                   ((complex_sub:complex->complex->complex) (w:complex)
                   (z:complex))
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))))
                  (e:real) [18]
              proof
                assume (real_lt:real->real->bool)
                       ((complex_norm:complex->real)
                       ((complex_sub:complex->complex->complex)
                        (w:complex)
                       (z:complex)))
                       (d:real) [19];
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((complex_norm:complex->real)
                       ((complex_sub:complex->complex->complex)
                        (w:complex)
                       (z:complex))) [20];
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex))) /\
                (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))
                (d:real) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))) /\
                (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex))))
                (m:real) [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_TRANS; REAL_LT_IMP_LE; COMPLEX_NORM_POS]),2,8,11,10,16,15,14,20,19;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex) (w:complex)
                 (z:complex)))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))))
                ((real_mul:real->real->real) (d:real) (m:real)) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),2,8,11,10,16,15,14,20,19,21;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex) (w:complex)
                 (z:complex)))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))))
                ((real_mul:real->real->real) (d:real) (m:real)) /\
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) (d:real) (m:real))
                (e:real) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_LT_RDIV_EQ]),2,8,11,10,16,15,14,20,19,22;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex)))
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex)))))
                    (y:real) /\
                    (real_lt:real->real->bool) (y:real) (e:real) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d * m:real")),2,8,11,10,16,15,14,20,19,23;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex) (w:complex)
                 (z:complex)))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))))
                (e:real) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),2,8,11,10,16,15,14,20,19,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),2,8,11,10,16,15,14,20,19,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,8,11,10,16,15,14,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,8,11,10,16,15,14,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),2,8,11,10,13;
        !(e':real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e':real) /\
            (real_lt:real->real->bool) (e':real)
            ((real_of_num:num->real)1) /\
            (real_lt:real->real->bool) (e':real)
            ((real_div:real->real->real) (e:real) (m:real))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e':real) /\
                (!(w:complex).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex))) /\
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex)))
                     (e':real)
                     ==> (real_lt:real->real->bool)
                         ((complex_norm:complex->real)
                         ((complex_mul:complex->complex->complex)
                          ((complex_sub:complex->complex->complex)
                           (w:complex)
                          (z:complex))
                         ((poly:(complex)list->complex->complex)
                          (t:(complex)list)
                         ((complex_sub:complex->complex->complex)
                          (w:complex)
                         (z:complex)))))
                         (e:real)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:real")),2,8,11,10,12;
        (?(e':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e':real) /\
             (real_lt:real->real->bool) (e':real)
             ((real_of_num:num->real)1) /\
             (real_lt:real->real->bool) (e':real)
             ((real_div:real->real->real) (e:real) (m:real)))
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(w:complex).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex))) /\
                      (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_mul:complex->complex->complex)
                           ((complex_sub:complex->complex->complex)
                            (w:complex)
                           (z:complex))
                          ((poly:(complex)list->complex->complex)
                           (t:(complex)list)
                          ((complex_sub:complex->complex->complex)
                           (w:complex)
                          (z:complex)))))
                          (e:real))) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,8,11,10,26;
        ((real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_div:real->real->real) (e:real) (m:real))
         ==> (?(e':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e':real) /\
                  (real_lt:real->real->bool) (e':real)
                  ((real_of_num:num->real)1) /\
                  (real_lt:real->real->bool) (e':real)
                  ((real_div:real->real->real) (e:real) (m:real))))
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(w:complex).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex))) /\
                      (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((complex_norm:complex->real)
                          ((complex_mul:complex->complex->complex)
                           ((complex_sub:complex->complex->complex)
                            (w:complex)
                           (z:complex))
                          ((poly:(complex)list->complex->complex)
                           (t:(complex)list)
                          ((complex_sub:complex->complex->complex)
                           (w:complex)
                          (z:complex)))))
                          (e:real))) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_LT_01]),2,8,11,10,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "&1"; parse_term "e / m:real"] REAL_DOWN2)),2,8,11,10,28;
      (?(m:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (m:real) /\
           (!(z:complex).
                (real_le:real->real->bool)
                ((complex_norm:complex->real) (z:complex))
                ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    (z:complex)))
                    (m:real)))
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(w:complex).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((complex_norm:complex->real)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex))) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex)))
                    (d:real)
                    ==> (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((complex_mul:complex->complex->complex)
                         ((complex_sub:complex->complex->complex)
                          (w:complex)
                         (z:complex))
                        ((poly:(complex)list->complex->complex)
                         (t:(complex)list)
                        ((complex_sub:complex->complex->complex)
                         (w:complex)
                        (z:complex)))))
                        (e:real))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:real") STRIP_ASSUME_TAC)),2,8,9;
      ?(d:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real) /\
          (!(w:complex).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex) (w:complex)
               (z:complex))) /\
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex) (w:complex)
               (z:complex)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_mul:complex->complex->complex)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex))
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   ((complex_sub:complex->complex->complex) (w:complex)
                   (z:complex)))))
                   (e:real)) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:complex list"; parse_term "&1"] POLY_BOUND_EXISTS)),2,8,29;
      ?(d:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real) /\
          (!(w:complex).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex) (w:complex)
               (z:complex))) /\
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((complex_sub:complex->complex->complex) (w:complex)
               (z:complex)))
               (d:real)
               ==> (real_lt:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_sub:complex->complex->complex)
                    ((complex_add:complex->complex->complex)
                     (h:complex)
                    ((complex_mul:complex->complex->complex)
                     ((complex_sub:complex->complex->complex)
                      (w:complex)
                     (z:complex))
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    ((complex_sub:complex->complex->complex)
                     (w:complex)
                    (z:complex)))))
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex)
                    ((Cx:real->complex) ((real_of_num:num->real)0))
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   ((Cx:real->complex) ((real_of_num:num->real)0)))))))
                   (e:real)) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_ADD_SUB]),2,8,30;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly]),2,8,31;
    !(p:(complex)list).
        ?(d:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real) /\
            (!(w:complex).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex) (w:complex)
                 (z:complex))) /\
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex) (w:complex)
                 (z:complex)))
                 (d:real)
                 ==> (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_sub:complex->complex->complex)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      ((complex_sub:complex->complex->complex)
                       (w:complex)
                      (z:complex)))
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     ((Cx:real->complex) ((real_of_num:num->real)0)))))
                     (e:real)) [32]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,6,7;
    ?(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(w:complex).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex))) /\
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 ((Cx:real->complex) ((real_of_num:num->real)0)))))
                 (e:real)) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "q:complex list"), (parse_term "p:complex list"))),2,32;
    ?(d:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (d:real) /\
        (!(w:complex).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex))) /\
             (real_lt:real->real->bool)
             ((complex_norm:complex->real)
             ((complex_sub:complex->complex->complex) (w:complex)
             (z:complex)))
             (d:real)
             ==> (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_sub:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (q:(complex)list)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                 ((poly:(complex)list->complex->complex)
                  (q:(complex)list)
                 ((complex_sub:complex->complex->complex) (z:complex)
                 (z:complex)))))
                 (e:real)) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_SUB_REFL]),2,33;
    (!(w:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         (w:complex) =
         (poly:(complex)list->complex->complex) (q:(complex)list)
         ((complex_sub:complex->complex->complex) (w:complex)
         (z:complex)))
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(w:complex).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex))) /\
                  (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex))
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex))))
                      (e:real))) [35]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),2,34;
    (!(w:complex).
         (poly:(complex)list->complex->complex) (p:(complex)list)
         ((complex_add:complex->complex->complex) (z:complex)
         ((complex_sub:complex->complex->complex) (w:complex)
         (z:complex))) =
         (poly:(complex)list->complex->complex) (q:(complex)list)
         ((complex_sub:complex->complex->complex) (w:complex)
         (z:complex)))
    ==> (?(d:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (d:real) /\
             (!(w:complex).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex))) /\
                  (real_lt:real->real->bool)
                  ((complex_norm:complex->real)
                  ((complex_sub:complex->complex->complex) (w:complex)
                  (z:complex)))
                  (d:real)
                  ==> (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((complex_sub:complex->complex->complex)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex))
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex))))
                      (e:real))) [36]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_SUB_ADD2]),2,35;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) ((o) MP_TAC (GEN (parse_term "w:complex"))) SYM)
     (SPEC
        (parse_term
           "(complex_sub:complex->complex->complex) (w:complex) (z:complex)")))),2,36;
  (?(q:(complex)list).
       (LENGTH:(complex)list->num) (q:(complex)list) =
       (LENGTH:(complex)list->num) (p:(complex)list) /\
       (!(x:complex).
            (poly:(complex)list->complex->complex) (q:(complex)list)
            (x:complex) =
            (poly:(complex)list->complex->complex) (p:(complex)list)
            ((complex_add:complex->complex->complex) (z:complex)
            (x:complex))))
  ==> (?(d:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (d:real) /\
           (!(w:complex).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex))) /\
                (real_lt:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_sub:complex->complex->complex) (w:complex)
                (z:complex)))
                (d:real)
                ==> (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((complex_sub:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (w:complex))
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex))))
                    (e:real))) [37]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "q:complex list") ((o) MP_TAC CONJUNCT2))),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "z:complex"; parse_term "p:complex list"] POLY_OFFSET)),2,37;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence a polynomial attains minimum on a closed disc in the complex plane. *)
(* ------------------------------------------------------------------------- *)

let POLY_MINIMUM_MODULUS_DISC = Miz3_inline.prove
 (`!p r. ?z. !w. norm(w) <= r ==> norm(poly p z) <= norm(poly p w)`,
  ("@binding:Complex/fundamental.ml:281:4:POLY_MINIMUM_MODULUS_DISC:0", {miz|!(p:(complex)list) (r:real).
    ?(z:complex).
        !(w:complex).
            (real_le:real->real->bool)
            ((complex_norm:complex->real) (w:complex))
            (r:real)
            ==> (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (p:(complex)list)
                (z:complex)))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (p:(complex)list)
                (w:complex))) [1]
proof
  !(r:real) (p:(complex)list).
      ?(z:complex).
          !(w:complex).
              (real_le:real->real->bool)
              ((complex_norm:complex->real) (w:complex))
              (r:real)
              ==> (real_le:real->real->bool)
                  ((complex_norm:complex->real)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  (z:complex)))
                  ((complex_norm:complex->real)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  (w:complex))) [2]
  proof
    let r be real;
    let p be (complex)list;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r:real)
    ==> (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real) (w:complex))
                 (r:real)
                 ==> (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (w:complex)))) [3]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) [4];
      (real_le:real->real->bool)
      ((complex_norm:complex->real)
      ((Cx:real->complex) ((real_of_num:num->real)0)))
      (r:real) /\
      (complex_norm:complex->real)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      ((Cx:real->complex) ((real_of_num:num->real)0))) =
      (real_neg:real->real)
      ((real_neg:real->real)
      ((complex_norm:complex->real)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      ((Cx:real->complex) ((real_of_num:num->real)0))))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_NEG_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM]),4;
      ?(x:real) (z:complex).
          (real_le:real->real->bool)
          ((complex_norm:complex->real) (z:complex))
          (r:real) /\
          (complex_norm:complex->real)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex)) =
          (real_neg:real->real) (x:real) [6] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term
     "(real_neg:real->real)\n((complex_norm:complex->real)\n((poly:(complex)list->complex->complex) (p:(complex)list)\n((Cx:real->complex) ((real_of_num:num->real)0))))";
  parse_term "Cx(&0)"]),4,5;
      !(x:real) (z:complex).
          (real_le:real->real->bool)
          ((complex_norm:complex->real) (z:complex))
          (r:real) /\
          (real_neg:real->real) (x:real) =
          (complex_norm:complex->real)
          ((poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex))
          ==> (real_lt:real->real->bool)
              ((real_neg:real->real) ((real_of_num:num->real)1))
              ((complex_norm:complex->real)
              ((poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex))) [7]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [REAL_ARITH (parse_term "&0 <= x ==> --(&1) < x"); COMPLEX_NORM_POS]),4;
      !(x:real).
          (?(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real) /\
               (real_neg:real->real) (x:real) =
               (complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (z:complex)))
          ==> (real_lt:real->real->bool)
              ((real_neg:real->real) ((real_of_num:num->real)1))
              ((real_neg:real->real) (x:real)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),4,7;
      !(x:real).
          (?(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real) /\
               (real_neg:real->real) (x:real) =
               (complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (z:complex)))
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x < &1 <=>  --(&1) < --x")]),4,8;
      !(x:real).
          (?(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real) /\
               (complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (z:complex)) =
               (real_neg:real->real) (x:real))
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a = --b) <=> (--b = a:real)")]),4,9;
      ?(z:real).
          !(x:real).
              (?(z:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (z:complex))
                   (r:real) /\
                   (complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (z:complex)) =
                   (real_neg:real->real) (x:real))
              ==> (real_lt:real->real->bool) (x:real) (z:real) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1")),4,10;
      (?(x:real) (z:complex).
           (real_le:real->real->bool)
           ((complex_norm:complex->real) (z:complex))
           (r:real) /\
           (complex_norm:complex->real)
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (z:complex)) =
           (real_neg:real->real) (x:real)) /\
      (?(z:real).
           !(x:real).
               (?(z:complex).
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (z:complex))
                    (r:real) /\
                    (complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)) =
                    (real_neg:real->real) (x:real))
               ==> (real_lt:real->real->bool) (x:real) (z:real)) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,6,11;
      !(s:real).
          (!(y:real).
               (?(x:real).
                    (?(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         (r:real) /\
                         (complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)) =
                         (real_neg:real->real) (x:real)) /\
                    (real_lt:real->real->bool) (y:real) (x:real)) =
               (real_lt:real->real->bool) (y:real) (s:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [13]
      proof
        let s be real;
        !(m:real).
            (real_neg:real->real) (s:real) = (m:real)
            ==> (!(y:real).
                     (?(x:real).
                          (?(z:complex).
                               (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               (z:complex))
                               (r:real) /\
                               (complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (z:complex)) =
                               (real_neg:real->real) (x:real)) /\
                          (real_lt:real->real->bool)
                          ((real_neg:real->real) (x:real))
                          ((real_neg:real->real) (y:real))) =
                     (real_lt:real->real->bool) (m:real)
                     ((real_neg:real->real) (y:real)))
            ==> (?(z:complex).
                     !(w:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (w:complex))
                         (r:real)
                         ==> (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (z:complex)))
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (w:complex)))) [14]
        proof
          let m be real;
          assume (real_neg:real->real) (s:real) = (m:real) [15];
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real)
               ==> (real_le:real->real->bool) (m:real)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (p:(complex)list)
                   (z:complex))))
          ==> (!(y:real).
                   (?(z:complex).
                        (real_le:real->real->bool)
                        ((complex_norm:complex->real) (z:complex))
                        (r:real) /\
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex)))
                        (y:real)) =
                   (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [16]
          proof
            assume !(z:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (z:complex))
                       (r:real)
                       ==> (real_le:real->real->bool) (m:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex))) [17];
            !(s:num->complex).
                (!(n:num).
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     ((s:num->complex) (n:num))))
                     ((real_add:real->real->real) (m:real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num))))))
                ==> (!(n:num).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real)
                         ((s:num->complex) (n:num)))
                         (r:real))
                ==> (?(z:complex).
                         !(w:complex).
                             (real_le:real->real->bool)
                             ((complex_norm:complex->real) (w:complex))
                             (r:real)
                             ==> (real_le:real->real->bool)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 (z:complex)))
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 (w:complex)))) [18]
            proof
              let s be num->complex;
              assume !(n:num).
                         (real_lt:real->real->bool)
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         ((s:num->complex) (n:num))))
                         ((real_add:real->real->real) (m:real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((SUC:num->num)
                                                 (n:num))))) [19];
              assume !(n:num).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real)
                         ((s:num->complex) (n:num)))
                         (r:real) [20];
              !(z:complex) (f:num->num).
                  (!(e:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (e:real)
                       ==> (?(N:num).
                                !(n:num).
                                    (n:num) >= (N:num)
                                    ==> (real_lt:real->real->bool)
                                        ((complex_norm:complex->real)
                                        ((complex_sub:complex->complex->complex)
                                         ((s:num->complex)
                                         ((f:num->num) (n:num)))
                                        (z:complex)))
                                        (e:real)))
                  ==> (subseq:(num->num)->bool) (f:num->num)
                  ==> (?(z:complex).
                           !(w:complex).
                               (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               (w:complex))
                               (r:real)
                               ==> (real_le:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (z:complex)))
                                   ((complex_norm:complex->real)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (w:complex)))) [21]
              proof
                let z be complex;
                let f be num->num;
                assume !(e:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (e:real)
                           ==> (?(N:num).
                                    !(n:num).
                                        (n:num) >= (N:num)
                                        ==> (real_lt:real->real->bool)
                                            ((complex_norm:complex->real)
                                            ((complex_sub:complex->complex->complex)
                                             ((s:num->complex)
                                             ((f:num->num) (n:num)))
                                            (z:complex)))
                                            (e:real)) [22];
                assume (subseq:(num->num)->bool) (f:num->num) [23];
                !(w:complex).
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (w:complex))
                    (r:real)
                    ==> (real_le:real->real->bool)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex)))
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (w:complex))) [24]
                proof
                  let w be complex;
                  (real_le:real->real->bool)
                  ((complex_norm:complex->real) (w:complex))
                  (r:real)
                  ==> (real_le:real->real->bool)
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex)))
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (w:complex))) [25]
                  proof
                    assume (real_le:real->real->bool)
                           ((complex_norm:complex->real) (w:complex))
                           (r:real) [26];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)))
                    (m:real)))
                    ==> (F:bool) [27]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((complex_norm:complex->real)
                              ((poly:(complex)list->complex->complex)
                               (p:(complex)list)
                              (z:complex)))
                             (m:real))) [28];
                      !(e:real).
                          (real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                          (m:real)) =
                          (e:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (e:real)
                          ==> (F:bool) [29]
                      proof
                        let e be real;
                        assume (real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex)))
                               (m:real)) =
                               (e:real) [30];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (e:real) [31];
                        !(d:real).
                            (!(w:complex).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((complex_norm:complex->real)
                                 ((complex_sub:complex->complex->complex)
                                  (w:complex)
                                 (z:complex))) /\
                                 (real_lt:real->real->bool)
                                 ((complex_norm:complex->real)
                                 ((complex_sub:complex->complex->complex)
                                  (w:complex)
                                 (z:complex)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      ((poly:(complex)list->complex->complex)
                                       (p:(complex)list)
                                      (w:complex))
                                     ((poly:(complex)list->complex->complex)
                                      (p:(complex)list)
                                     (z:complex))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)2)))
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (d:real)
                            ==> (F:bool) [32]
                        proof
                          let d be real;
                          assume !(w:complex).
                                     (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      (w:complex)
                                     (z:complex))) /\
                                     (real_lt:real->real->bool)
                                     ((complex_norm:complex->real)
                                     ((complex_sub:complex->complex->complex)
                                      (w:complex)
                                     (z:complex)))
                                     (d:real)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((poly:(complex)list->complex->complex)
                                           (p:(complex)list)
                                          (w:complex))
                                         ((poly:(complex)list->complex->complex)
                                          (p:(complex)list)
                                         (z:complex))))
                                         ((real_div:real->real->real)
                                          (e:real)
                                         ((real_of_num:num->real)2)) [33];
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (d:real) [34];
                          !(u:complex).
                              (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               (u:complex)
                              (z:complex)))
                              (d:real)
                              ==> (real_lt:real->real->bool)
                                  ((complex_norm:complex->real)
                                  ((complex_sub:complex->complex->complex)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (u:complex))
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  (z:complex))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)2)) [35]
                          proof
                            let u be complex;
                            (u:complex) = (z:complex)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 (u:complex)
                                (z:complex)))
                                (d:real)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 (u:complex))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [36]
                            proof
                              assume (u:complex) = (z:complex) [37];
                            qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [COMPLEX_SUB_REFL;
  REAL_LT_DIV;
  REAL_OF_NUM_LT;
  ARITH;
  COMPLEX_NORM_CX;
  REAL_ABS_NUM]),4,15,17,20,19,23,22,26,31,30,34,33,37;
                            ~((u:complex) = (z:complex))
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 (u:complex)
                                (z:complex)))
                                (d:real)
                            ==> (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 (u:complex))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [38]
                            proof
                              assume ~((u:complex) = (z:complex)) [39];
                              (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               (u:complex)
                              (z:complex)))
                              (d:real)
                              ==> (real_lt:real->real->bool)
                                  ((complex_norm:complex->real)
                                  ((complex_sub:complex->complex->complex)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (u:complex))
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  (z:complex))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)2)) [40]
                              proof
                                assume (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        (u:complex)
                                       (z:complex)))
                                       (d:real) [41];
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 (u:complex)
                                (z:complex))) [42]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [COMPLEX_NORM_NZ; COMPLEX_SUB_0]),4,15,17,20,19,23,22,26,31,30,34,33,39,41;
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 (u:complex)
                                (z:complex))) /\
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 (u:complex)
                                (z:complex)))
                                (d:real) [43]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,15,17,20,19,23,22,26,31,30,34,33,39,41,42;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,15,17,20,19,23,22,26,31,30,34,33,39,41,43;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_SUB_REFL;
  REAL_LT_DIV;
  REAL_OF_NUM_LT;
  ARITH;
  COMPLEX_NORM_CX;
  REAL_ABS_NUM]),4,15,17,20,19,23,22,26,31,30,34,33,39,40;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = z:complex")),4,15,17,20,19,23,22,26,31,30,34,33,36,38;
                          !(w:complex).
                              (real_lt:real->real->bool)
                              ((complex_norm:complex->real)
                              ((complex_sub:complex->complex->complex)
                               (w:complex)
                              (z:complex)))
                              (d:real)
                              ==> (real_lt:real->real->bool)
                                  ((complex_norm:complex->real)
                                  ((complex_sub:complex->complex->complex)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (w:complex))
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  (z:complex))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)2)) [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:complex")),4,15,17,20,19,23,22,26,31,30,34,33,35;
                          (!(w:complex).
                               (real_lt:real->real->bool)
                               ((complex_norm:complex->real)
                               ((complex_sub:complex->complex->complex)
                                (w:complex)
                               (z:complex)))
                               (d:real)
                               ==> (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    ((poly:(complex)list->complex->complex)
                                     (p:(complex)list)
                                    (w:complex))
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (z:complex))))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)2)))
                          ==> (F:bool) [45]
                          proof
                            assume !(w:complex).
                                       (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        (w:complex)
                                       (z:complex)))
                                       (d:real)
                                       ==> (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((complex_sub:complex->complex->complex)
                                            ((poly:(complex)list->complex->complex)
                                             (p:(complex)list)
                                            (w:complex))
                                           ((poly:(complex)list->complex->complex)
                                            (p:(complex)list)
                                           (z:complex))))
                                           ((real_div:real->real->real)
                                            (e:real)
                                           ((real_of_num:num->real)2)) [46];
                            !(N1:num).
                                (!(n:num).
                                     (N1:num) <= (n:num)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((s:num->complex)
                                          ((f:num->num) (n:num)))
                                         (z:complex)))
                                         (d:real))
                                ==> (F:bool) [47]
                            proof
                              let N1 be num;
                              assume !(n:num).
                                         (N1:num) <= (n:num)
                                         ==> (real_lt:real->real->bool)
                                             ((complex_norm:complex->real)
                                             ((complex_sub:complex->complex->complex)
                                              ((s:num->complex)
                                              ((f:num->num) (n:num)))
                                             (z:complex)))
                                             (d:real) [48];
                              !(N2:num).
                                  (real_le:real->real->bool)
                                  ((real_div:real->real->real)
                                   ((real_of_num:num->real)2)
                                  (e:real))
                                  ((real_of_num:num->real)(N2:num))
                                  ==> (F:bool) [49]
                              proof
                                let N2 be num;
                                assume (real_le:real->real->bool)
                                       ((real_div:real->real->real)
                                        ((real_of_num:num->real)2)
                                       (e:real))
                                       ((real_of_num:num->real)(N2:num)) [50];
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))
                                (z:complex)))
                                (d:real) [51]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_ADD]),4,15,17,20,19,23,26,31,30,34,33,46,48,50;
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [52]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,15,17,20,19,23,26,31,30,34,33,46,48,50,51;
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))) /\
                                (real_le:real->real->bool)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((f:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))) [53]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE; LT_0; LE_SUC; SEQ_SUBLE]),4,15,17,20,19,23,26,31,30,34,33,46,48,50;
                                (real_le:real->real->bool)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((f:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))))
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))) [54]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,15,17,20,19,23,26,31,30,34,33,46,48,50,53;
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                ((s:num->complex)
                                ((f:num->num) ((N1:num) + (N2:num))))))
                                ((real_add:real->real->real) (m:real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((f:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))))) /\
                                (real_le:real->real->bool)
                                ((real_add:real->real->real) (m:real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((f:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))))
                                ((real_add:real->real->real) (m:real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))) [55]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LE_LADD]),4,15,17,20,19,23,26,31,30,34,33,46,48,50,54;
                                ?(y:real).
                                    (real_lt:real->real->bool)
                                    ((complex_norm:complex->real)
                                    ((poly:(complex)list->complex->complex)
                                     (p:(complex)list)
                                    ((s:num->complex)
                                    ((f:num->num)
                                    ((N1:num) + (N2:num))))))
                                    (y:real) /\
                                    (real_le:real->real->bool) (y:real)
                                    ((real_add:real->real->real)
                                     (m:real)
                                    ((real_inv:real->real)
                                    ((real_of_num:num->real)((SUC:num->num)
                                                            ((N1:num) +
                                                             (N2:num)))))) [56]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m + inv(&(SUC(f(N1 + N2:num))))")),4,15,17,20,19,23,26,31,30,34,33,46,48,50,55;
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                ((s:num->complex)
                                ((f:num->num) ((N1:num) + (N2:num))))))
                                ((real_add:real->real->real) (m:real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))) [57]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,15,17,20,19,23,26,31,30,34,33,46,48,50,56;
                                (real_le:real->real->bool) (m:real)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                ((s:num->complex)
                                ((f:num->num) ((N1:num) + (N2:num)))))) /\
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                ((s:num->complex)
                                ((f:num->num) ((N1:num) + (N2:num))))))
                                ((real_add:real->real->real) (m:real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))) [58]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,15,17,20,19,23,26,31,30,34,33,46,48,50,57;
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))))
                                (m:real)))
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))) [59]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "m <= x /\\ x < m + e ==> abs(x - m:real) < e"))),4,15,17,20,19,23,26,31,30,34,33,46,48,50,58;
                                (N2:num) <=
                                (SUC:num->num) ((N1:num) + (N2:num)) [60]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,15,17,20,19,23,26,31,30,34,33,46,48,50;
                                (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)2)
                                (e:real))
                                ((real_of_num:num->real)(N2:num)) /\
                                (real_le:real->real->bool)
                                ((real_of_num:num->real)(N2:num))
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))) [61]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_LE]),4,15,17,20,19,23,26,31,30,34,33,46,48,50,60;
                                ?(y:real).
                                    (real_le:real->real->bool)
                                    ((real_div:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (e:real))
                                    (y:real) /\
                                    (real_le:real->real->bool) (y:real)
                                    ((real_of_num:num->real)((SUC:num->num)
                                                            ((N1:num) +
                                                             (N2:num)))) [62]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&N2")),4,15,17,20,19,23,26,31,30,34,33,46,48,50,61;
                                (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)2)
                                (e:real))
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))) [63]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,15,17,20,19,23,26,31,30,34,33,46,48,50,62;
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)2)
                                (e:real)) /\
                                (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)2)
                                (e:real))
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))) [64]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),4,15,17,20,19,23,26,31,30,34,33,46,48,50,63;
                                (real_le:real->real->bool)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))
                                ((real_inv:real->real)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)2)
                                (e:real))) [65]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),4,15,17,20,19,23,26,31,30,34,33,46,48,50,64;
                                (real_le:real->real->bool)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [66]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_DIV]),4,15,17,20,19,23,26,31,30,34,33,46,48,50,65;
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))))
                                (m:real)))
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num))))) /\
                                (real_le:real->real->bool)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)((SUC:num->num)
                                                        ((N1:num) +
                                                         (N2:num)))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [67]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,15,17,20,19,23,26,31,30,34,33,46,48,50,59,66;
                                ?(y:real).
                                    (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((complex_norm:complex->real)
                                     ((poly:(complex)list->complex->complex)
                                      (p:(complex)list)
                                     ((s:num->complex)
                                     ((f:num->num)
                                     ((N1:num) + (N2:num))))))
                                    (m:real)))
                                    (y:real) /\
                                    (real_le:real->real->bool) (y:real)
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)2)) [68]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&(SUC(N1 + N2)))")),4,15,17,20,19,23,26,31,30,34,33,46,48,50,67;
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))))
                                (m:real)))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) [69]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,15,17,20,19,23,26,31,30,34,33,46,48,50,68;
                                (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))))
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex)))))
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex)))) [70]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_NORM_ABS_NORM]),4,15,17,20,19,23,26,31,30,34,33,46,48,50;
                                (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 (z:complex)))
                                (m:real)))
                                ((real_add:real->real->real)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((complex_norm:complex->real)
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  ((s:num->complex)
                                  ((f:num->num) ((N1:num) + (N2:num))))))
                                 (m:real)))
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))) [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(real_le:real->real->bool)\n((real_abs:real->real)\n((real_sub:real->real->real) ((complex_norm:complex->real) (psfn:complex))\n((complex_norm:complex->real) (pz:complex))))\n((complex_norm:complex->real)\n((complex_sub:complex->complex->complex) (psfn:complex) (pz:complex)))\n==> (real_le:real->real->bool)\n    ((real_abs:real->real)\n    ((real_sub:real->real->real) ((complex_norm:complex->real) (pz:complex))\n    (m:real)))\n    ((real_add:real->real->real)\n     ((real_abs:real->real)\n     ((real_sub:real->real->real)\n      ((complex_norm:complex->real) (psfn:complex))\n     (m:real)))\n    ((complex_norm:complex->real)\n    ((complex_sub:complex->complex->complex) (psfn:complex) (pz:complex))))"))),4,15,17,20,19,23,26,31,30,34,33,46,48,50,70;
                                (real_le:real->real->bool) (e:real)
                                ((real_add:real->real->real)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((complex_norm:complex->real)
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  ((s:num->complex)
                                  ((f:num->num) ((N1:num) + (N2:num))))))
                                 (m:real)))
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))) [72]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "e"),4,15,17,20,19,23,26,31,30,34,33,46,48,50,71;
                                (real_le:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)))
                                ((real_add:real->real->real)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((complex_norm:complex->real)
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  ((s:num->complex)
                                  ((f:num->num) ((N1:num) + (N2:num))))))
                                 (m:real)))
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))) [73]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH]),4,15,17,20,19,23,26,31,30,34,33,46,48,50,72;
                                (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((complex_norm:complex->real)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num))))))
                                (m:real)))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)) /\
                                (real_le:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2)))
                                ((real_add:real->real->real)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((complex_norm:complex->real)
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  ((s:num->complex)
                                  ((f:num->num) ((N1:num) + (N2:num))))))
                                 (m:real)))
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))) [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,15,17,20,19,23,26,31,30,34,33,46,48,50,69,73;
                                ?(m:real).
                                    (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((complex_norm:complex->real)
                                     ((poly:(complex)list->complex->complex)
                                      (p:(complex)list)
                                     ((s:num->complex)
                                     ((f:num->num)
                                     ((N1:num) + (N2:num))))))
                                    (m:real)))
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)2)) /\
                                    (real_le:real->real->bool)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)2)))
                                    ((real_add:real->real->real)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((complex_norm:complex->real)
                                      ((poly:(complex)list->complex->complex)
                                       (p:(complex)list)
                                      ((s:num->complex)
                                      ((f:num->num)
                                      ((N1:num) + (N2:num))))))
                                     (m:real)))
                                    ((complex_norm:complex->real)
                                    ((complex_sub:complex->complex->complex)
                                     ((poly:(complex)list->complex->complex)
                                      (p:(complex)list)
                                     ((s:num->complex)
                                     ((f:num->num)
                                     ((N1:num) + (N2:num)))))
                                    ((poly:(complex)list->complex->complex)
                                     (p:(complex)list)
                                    (z:complex))))) [75]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:real")),4,15,17,20,19,23,26,31,30,34,33,46,48,50,74;
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((complex_sub:complex->complex->complex)
                                 ((poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                 ((s:num->complex)
                                 ((f:num->num) ((N1:num) + (N2:num)))))
                                ((poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                (z:complex))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)2))
                                ==> (F:bool) [76]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "!(m:real).\n    (real_lt:real->real->bool)\n    ((real_abs:real->real)\n    ((real_sub:real->real->real)\n     ((complex_norm:complex->real) (psfn:complex))\n    (m:real)))\n    (e2:real) /\\\n    (real_le:real->real->bool)\n    ((real_mul:real->real->real) ((real_of_num:num->real)2) (e2:real))\n    ((real_add:real->real->real)\n     ((real_abs:real->real)\n     ((real_sub:real->real->real)\n      ((complex_norm:complex->real) (psfn:complex))\n     (m:real)))\n    ((complex_norm:complex->real)\n    ((complex_sub:complex->complex->complex) (psfn:complex) (pz:complex))))\n    ==> (real_lt:real->real->bool)\n        ((complex_norm:complex->real)\n        ((complex_sub:complex->complex->complex) (psfn:complex) (pz:complex)))\n        (e2:real)\n    ==> (F:bool)"))),4,15,17,20,19,23,26,31,30,34,33,46,48,50,75;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(real_lt:real->real->bool)\n((complex_norm:complex->real)\n((complex_sub:complex->complex->complex)\n ((poly:(complex)list->complex->complex) (p:(complex)list)\n ((s:num->complex) ((f:num->num) ((N1:num) + (N2:num)))))\n((poly:(complex)list->complex->complex) (p:(complex)list) (z:complex))))\n((real_div:real->real->real) (e:real) ((real_of_num:num->real)2))")
  MP_TAC),4,15,17,20,19,23,26,31,30,34,33,46,48,50,52,76;
                              (?(n:num).
                                   (real_le:real->real->bool)
                                   ((real_div:real->real->real)
                                    ((real_of_num:num->real)2)
                                   (e:real))
                                   ((real_of_num:num->real)(n:num)))
                              ==> (F:bool) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N2:num") ASSUME_TAC)),4,15,17,20,19,23,26,31,30,34,33,46,48,49;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "&2 / e") REAL_ARCH_SIMPLE)),4,15,17,20,19,23,26,31,30,34,33,46,48,77;
                            ~(?(N:num).
                                  !(n:num).
                                      (N:num) <= (n:num)
                                      ==> (real_lt:real->real->bool)
                                          ((complex_norm:complex->real)
                                          ((complex_sub:complex->complex->complex)
                                           ((s:num->complex)
                                           ((f:num->num) (n:num)))
                                          (z:complex)))
                                          (d:real)) [78]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N1:num") ASSUME_TAC)),4,15,17,20,19,23,26,31,30,34,33,46,47;
                            ((real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (d:real)
                             ==> (?(N:num).
                                      !(n:num).
                                          (n:num) >= (N:num)
                                          ==> (real_lt:real->real->bool)
                                              ((complex_norm:complex->real)
                                              ((complex_sub:complex->complex->complex)
                                               ((s:num->complex)
                                               ((f:num->num) (n:num)))
                                              (z:complex)))
                                              (d:real)))
                            ==> (F:bool) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GE]),4,15,17,20,19,23,26,31,30,34,33,46,78;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "d:real")))),4,15,17,20,19,23,22,26,31,30,34,33,46,79;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(w:complex).\n    (real_lt:real->real->bool)\n    ((complex_norm:complex->real)\n    ((complex_sub:complex->complex->complex) (w:complex) (z:complex)))\n    (d:real)\n    ==> (real_lt:real->real->bool)\n        ((complex_norm:complex->real)\n        ((complex_sub:complex->complex->complex)\n         ((poly:(complex)list->complex->complex) (p:(complex)list)\n         (w:complex))\n        ((poly:(complex)list->complex->complex) (p:(complex)list)\n        (z:complex))))\n        ((real_div:real->real->real) (e:real) ((real_of_num:num->real)2))")
  MP_TAC),4,15,17,20,19,23,22,26,31,30,34,33,44,45;
                        ~(?(d:real).
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (d:real) /\
                              (!(w:complex).
                                   (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    (w:complex)
                                   (z:complex))) /\
                                   (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((complex_sub:complex->complex->complex)
                                    (w:complex)
                                   (z:complex)))
                                   (d:real)
                                   ==> (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        ((poly:(complex)list->complex->complex)
                                         (p:(complex)list)
                                        (w:complex))
                                       ((poly:(complex)list->complex->complex)
                                        (p:(complex)list)
                                       (z:complex))))
                                       ((real_div:real->real->real)
                                        (e:real)
                                       ((real_of_num:num->real)2)))) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:real") STRIP_ASSUME_TAC)),4,15,17,20,19,23,22,26,31,30,32;
                        ((real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_div:real->real->real) (e:real)
                         ((real_of_num:num->real)2))
                         ==> (?(d:real).
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (d:real) /\
                                  (!(w:complex).
                                       (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        (w:complex)
                                       (z:complex))) /\
                                       (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((complex_sub:complex->complex->complex)
                                        (w:complex)
                                       (z:complex)))
                                       (d:real)
                                       ==> (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((complex_sub:complex->complex->complex)
                                            ((poly:(complex)list->complex->complex)
                                             (p:(complex)list)
                                            (w:complex))
                                           ((poly:(complex)list->complex->complex)
                                            (p:(complex)list)
                                           (z:complex))))
                                           ((real_div:real->real->real)
                                            (e:real)
                                           ((real_of_num:num->real)2)))))
                        ==> (F:bool) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),4,15,17,20,19,23,22,26,31,30,80;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "p:complex list";
     parse_term "z:complex";
     parse_term "e / &2"] POLY_CONT)),4,15,17,20,19,23,22,26,31,30,81;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(e:real) =\n(real_abs:real->real)\n((real_sub:real->real->real)\n ((complex_norm:complex->real)\n ((poly:(complex)list->complex->complex) (p:(complex)list) (z:complex)))\n(m:real))")),4,15,17,20,19,23,22,26,28,29;
                    ~(real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex)))
                     (m:real))) [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,15,17,20,19,23,22,26,27;
                    (complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)) =
                    (m:real) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "~(&0 < abs(a - b)) ==> (a = b)"))),4,15,17,20,19,23,22,26,82;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(complex_norm:complex->real)\n((poly:(complex)list->complex->complex) (p:(complex)list) (z:complex)) =\n(m:real)")
  (fun th -> ASM_SIMP_TAC [th])),4,15,17,20,19,23,22,26,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,15,17,20,19,23,22,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:complex")),4,15,17,20,19,23,22,24;
              (?(f:num->num) (z:complex).
                   (subseq:(num->num)->bool) (f:num->num) /\
                   (!(e:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (e:real)
                        ==> (?(N:num).
                                 !(n:num).
                                     (n:num) >= (N:num)
                                     ==> (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((complex_sub:complex->complex->complex)
                                          ((s:num->complex)
                                          ((f:num->num) (n:num)))
                                         (z:complex)))
                                         (e:real))))
              ==> (?(z:complex).
                       !(w:complex).
                           (real_le:real->real->bool)
                           ((complex_norm:complex->real) (w:complex))
                           (r:real)
                           ==> (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (z:complex)))
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (w:complex)))) [84]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num->num")
     (X_CHOOSE_THEN (parse_term "z:complex") STRIP_ASSUME_TAC))),4,15,17,20,19,21;
              ((!(n:num).
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real)
                    ((s:num->complex) (n:num)))
                    (r:real))
               ==> (?(f:num->num) (z:complex).
                        (subseq:(num->num)->bool) (f:num->num) /\
                        (!(e:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (e:real)
                             ==> (?(N:num).
                                      !(n:num).
                                          (n:num) >= (N:num)
                                          ==> (real_lt:real->real->bool)
                                              (
                                              (complex_norm:complex->real)
                                              (
                                              (complex_sub:complex->complex->complex)
                                              (
                                              (s:num->complex)
                                              ((f:num->num) (n:num)))
                                              (z:complex)))
                                              (e:real)))))
              ==> (?(z:complex).
                       !(w:complex).
                           (real_le:real->real->bool)
                           ((complex_norm:complex->real) (w:complex))
                           (r:real)
                           ==> (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (z:complex)))
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (w:complex)))) [85]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,15,17,20,19,84;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "s:num->complex"; parse_term "r:real"]
     BOLZANO_WEIERSTRASS_COMPLEX_DISC)),4,15,17,20,19,85;
            (?(z:num->complex).
                 (!(n:num).
                      (real_le:real->real->bool)
                      ((complex_norm:complex->real)
                      ((z:num->complex) (n:num)))
                      (r:real)) /\
                 (!(n:num).
                      (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      ((z:num->complex) (n:num))))
                      ((real_add:real->real->real) (m:real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)((SUC:num->num) (n:num)))))))
            ==> (?(z:complex).
                     !(w:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (w:complex))
                         (r:real)
                         ==> (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (z:complex)))
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (w:complex)))) [86]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num->complex") STRIP_ASSUME_TAC)),4,15,17,18;
            (!(n:num).
                 ?(z:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real) (z:complex))
                     (r:real) /\
                     (real_lt:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)))
                     ((real_add:real->real->real) (m:real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num))))))
            ==> (?(z:complex).
                     !(w:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (w:complex))
                         (r:real)
                         ==> (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (z:complex)))
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (w:complex)))) [87]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM]),4,15,17,86;
            (!(n:num).
                 (?(z:complex).
                      (real_le:real->real->bool)
                      ((complex_norm:complex->real) (z:complex))
                      (r:real) /\
                      (real_lt:real->real->bool)
                      ((complex_norm:complex->real)
                      ((poly:(complex)list->complex->complex)
                       (p:(complex)list)
                      (z:complex)))
                      ((real_add:real->real->real) (m:real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)((SUC:num->num) (n:num)))))) =
                 (real_lt:real->real->bool) (m:real)
                 ((real_add:real->real->real) (m:real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num))))))
            ==> (?(z:complex).
                     !(w:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (w:complex))
                         (r:real)
                         ==> (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (z:complex)))
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (p:(complex)list)
                             (w:complex)))) [88]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LT_ADDR; REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0]),4,15,17,87;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPEC (parse_term "m + inv(&(SUC n))")))),4,15,17,88;
          (!(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real)
               ==> ~(real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)))
                    (m:real))
          ==> (!(y:real).
                   (?(z:complex).
                        (real_le:real->real->bool)
                        ((complex_norm:complex->real) (z:complex))
                        (r:real) /\
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex)))
                        (y:real)) =
                   (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [89]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NOT_LT]),4,15,16;
          (!(z:complex).
               ~((real_le:real->real->bool)
                 ((complex_norm:complex->real) (z:complex))
                 (r:real) /\
                 (real_lt:real->real->bool)
                 ((complex_norm:complex->real)
                 ((poly:(complex)list->complex->complex)
                  (p:(complex)list)
                 (z:complex)))
                 (m:real)))
          ==> (!(y:real).
                   (?(z:complex).
                        (real_le:real->real->bool)
                        ((complex_norm:complex->real) (z:complex))
                        (r:real) /\
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex)))
                        (y:real)) =
                   (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [90]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),4,15,89;
          (?(z:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real) (z:complex))
               (r:real) /\
               (real_lt:real->real->bool)
               ((complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (z:complex)))
               (m:real)) =
          (real_lt:real->real->bool) (m:real) (m:real)
          ==> (!(y:real).
                   (?(z:complex).
                        (real_le:real->real->bool)
                        ((complex_norm:complex->real) (z:complex))
                        (r:real) /\
                        (real_lt:real->real->bool)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                        (z:complex)))
                        (y:real)) =
                   (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [91]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_LT_REFL; NOT_EXISTS_THM]),4,15,90;
          (!(y:real).
               (?(z:complex).
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (z:complex))
                    (r:real) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)))
                    (y:real)) =
               (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [92]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th -> then_ (MP_TAC th) (MP_TAC (SPEC (parse_term "m:real") th)))),4,15,91;
          (!(y:real).
               (?(z:complex) (x:real).
                    (x:real) =
                    (real_neg:real->real)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex))) /\
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (z:complex))
                    (r:real) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)))
                    (y:real)) =
               (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [93]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; EXISTS_REFL]),4,15,92;
          (!(y:real).
               (?(z:complex) (x:real).
                    (real_neg:real->real) (x:real) =
                    (complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)) /\
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (z:complex))
                    (r:real) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)))
                    (y:real)) =
               (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [94]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(--a = b) <=> (a = --b:real)")]),4,15,93;
          (!(y:real).
               (?(x:real) (z:complex).
                    (real_neg:real->real) (x:real) =
                    (complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)) /\
                    (real_le:real->real->bool)
                    ((complex_norm:complex->real) (z:complex))
                    (r:real) /\
                    (real_lt:real->real->bool)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (p:(complex)list)
                    (z:complex)))
                    (y:real)) =
               (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [95]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),4,15,94;
          (!(y:real).
               (?(x:real).
                    (?(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         (r:real) /\
                         (complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)) =
                         (real_neg:real->real) (x:real)) /\
                    (real_lt:real->real->bool)
                    ((real_neg:real->real) (x:real))
                    (y:real)) =
               (real_lt:real->real->bool) (m:real) (y:real))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [96]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"P /\\\\ (m = --x) /\\\\ --x < y <=> (--x = m) /\\\\ P /\\\\ m < y\"),\n      (MESON_TAC [])) in\nREWRITE_TAC [LEFT_AND_EXISTS_THM; GSYM CONJ_ASSOC; lemma]"),4,15,95;
          (!(y:real).
               (?(x:real).
                    (?(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         (r:real) /\
                         (complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)) =
                         (real_neg:real->real) (x:real)) /\
                    (real_lt:real->real->bool)
                    ((real_neg:real->real) (x:real))
                    ((real_neg:real->real)
                    ((real_neg:real->real) (y:real)))) =
               (real_lt:real->real->bool) (m:real)
               ((real_neg:real->real) ((real_neg:real->real) (y:real))))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (w:complex))
                       (r:real)
                       ==> (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (z:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex)))) [97]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NEG_NEG]),4,15,96;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "y:real")))
     (SPEC (parse_term "--y:real")))),4,15,97;
        (!(y:real).
             (?(x:real).
                  (?(z:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real) (z:complex))
                       (r:real) /\
                       (complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (z:complex)) =
                       (real_neg:real->real) (x:real)) /\
                  (real_lt:real->real->bool)
                  ((real_neg:real->real) (x:real))
                  ((real_neg:real->real) (y:real))) =
             (real_lt:real->real->bool)
             ((real_neg:real->real) (s:real))
             ((real_neg:real->real) (y:real)))
        ==> (?(z:complex).
                 !(w:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real) (w:complex))
                     (r:real)
                     ==> (real_le:real->real->bool)
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)))
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (w:complex)))) [98]
          by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "m = --s:real")),4,14;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a < b <=> --b < --a:real")]),4,98;
      (?(s:real).
           !(y:real).
               (?(x:real).
                    (?(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         (r:real) /\
                         (complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)) =
                         (real_neg:real->real) (x:real)) /\
                    (real_lt:real->real->bool) (y:real) (x:real)) =
               (real_lt:real->real->bool) (y:real) (s:real))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (w:complex))
                   (r:real)
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (z:complex)))
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex)))) [99]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:real") MP_TAC)),4,13;
      ((?(x:real) (z:complex).
            (real_le:real->real->bool)
            ((complex_norm:complex->real) (z:complex))
            (r:real) /\
            (complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex)) =
            (real_neg:real->real) (x:real)) /\
       (?(z:real).
            !(x:real).
                (?(z:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real) (z:complex))
                     (r:real) /\
                     (complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)) =
                     (real_neg:real->real) (x:real))
                ==> (real_lt:real->real->bool) (x:real) (z:real))
       ==> (?(s:real).
                !(y:real).
                    (?(x:real).
                         (?(z:complex).
                              (real_le:real->real->bool)
                              ((complex_norm:complex->real)
                              (z:complex))
                              (r:real) /\
                              (complex_norm:complex->real)
                              ((poly:(complex)list->complex->complex)
                               (p:(complex)list)
                              (z:complex)) =
                              (real_neg:real->real) (x:real)) /\
                         (real_lt:real->real->bool) (y:real) (x:real)) =
                    (real_lt:real->real->bool) (y:real) (s:real)))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (w:complex))
                   (r:real)
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (z:complex)))
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex)))) [100]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),4,12,99;
      ((?(x:real).
            (\(x:real).
                 ?(z:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real) (z:complex))
                     (r:real) /\
                     (complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)) =
                     (real_neg:real->real) (x:real))
            (x:real)) /\
       (?(z:real).
            !(x:real).
                (\(x:real).
                     ?(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         (r:real) /\
                         (complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (z:complex)) =
                         (real_neg:real->real) (x:real))
                (x:real)
                ==> (real_lt:real->real->bool) (x:real) (z:real))
       ==> (?(s:real).
                !(y:real).
                    (?(x:real).
                         (\(x:real).
                              ?(z:complex).
                                  (real_le:real->real->bool)
                                  ((complex_norm:complex->real)
                                  (z:complex))
                                  (r:real) /\
                                  (complex_norm:complex->real)
                                  ((poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                  (z:complex)) =
                                  (real_neg:real->real) (x:real))
                         (x:real) /\
                         (real_lt:real->real->bool) (y:real) (x:real)) =
                    (real_lt:real->real->bool) (y:real) (s:real)))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real) (w:complex))
                   (r:real)
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (z:complex)))
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                       (w:complex)))) [101]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),4,100;
      ?(z:complex).
          !(w:complex).
              (real_le:real->real->bool)
              ((complex_norm:complex->real) (w:complex))
              (r:real)
              ==> (real_le:real->real->bool)
                  ((complex_norm:complex->real)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  (z:complex)))
                  ((complex_norm:complex->real)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  (w:complex))) [102] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\(x:real).\n    ?(z:complex).\n        (real_le:real->real->bool) ((complex_norm:complex->real) (z:complex))\n        (r:real) /\\\n        (complex_norm:complex->real)\n        ((poly:(complex)list->complex->complex) (p:(complex)list)\n        (z:complex)) =\n        (real_neg:real->real) (x:real)")
     REAL_SUP_EXISTS)),4,101;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,102;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0) (r:real)
    ==> (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real) (w:complex))
                 (r:real)
                 ==> (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (z:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (w:complex)))) [103]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              (r:real) [104];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [COMPLEX_NORM_POS; REAL_LE_TRANS]),104;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "&0 <= r")),3,103;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nonzero polynomial in z goes to infinity as z does.                       *)
(* ------------------------------------------------------------------------- *)

let POLY_INFINITY = Miz3_inline.prove
 (`!p a. EX (\b. ~(b = Cx(&0))) p
         ==> !d. ?r. !z. r <= norm(z) ==> d <= norm(poly (CONS a p) z)`,
  ("@binding:Complex/fundamental.ml:377:4:POLY_INFINITY:0", {miz|!(p:(complex)list) (a:complex).
    (EX:(complex->bool)->(complex)list->bool)
    (\(b:complex).
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))
    (p:(complex)list)
    ==> (!(d:real).
             ?(r:real).
                 !(z:complex).
                     (real_le:real->real->bool) (r:real)
                     ((complex_norm:complex->real) (z:complex))
                     ==> (real_le:real->real->bool) (d:real)
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          ((CONS:complex->(complex)list->(complex)list)
                           (a:complex)
                          (p:(complex)list))
                         (z:complex)))) [1]
proof
  !(a:complex).
      (EX:(complex->bool)->(complex)list->bool)
      (\(b:complex).
           ~((b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)))
      []
      ==> (!(d:real).
               ?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            [(a:complex)]
                           (z:complex)))) [2] by REWRITE_TAC [EX];
  !(h:complex) (t:(complex)list).
      (!(a:complex).
           (EX:(complex->bool)->(complex)list->bool)
           (\(b:complex).
                ~((b:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)))
           (t:(complex)list)
           ==> (!(d:real).
                    ?(r:real).
                        !(z:complex).
                            (real_le:real->real->bool) (r:real)
                            ((complex_norm:complex->real) (z:complex))
                            ==> (real_le:real->real->bool) (d:real)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 ((CONS:complex->(complex)list->(complex)list)
                                  (a:complex)
                                 (t:(complex)list))
                                (z:complex)))))
      ==> (!(a:complex).
               (EX:(complex->bool)->(complex)list->bool)
               (\(b:complex).
                    ~((b:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)))
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))
               ==> (!(d:real).
                        ?(r:real).
                            !(z:complex).
                                (real_le:real->real->bool) (r:real)
                                ((complex_norm:complex->real)
                                (z:complex))
                                ==> (real_le:real->real->bool) (d:real)
                                    ((complex_norm:complex->real)
                                    ((poly:(complex)list->complex->complex)
                                     ((CONS:complex->(complex)list->(complex)list)
                                      (a:complex)
                                     ((CONS:complex->(complex)list->(complex)list)
                                      (h:complex)
                                     (t:(complex)list)))
                                    (z:complex))))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume !(a:complex).
               (EX:(complex->bool)->(complex)list->bool)
               (\(b:complex).
                    ~((b:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)))
               (t:(complex)list)
               ==> (!(d:real).
                        ?(r:real).
                            !(z:complex).
                                (real_le:real->real->bool) (r:real)
                                ((complex_norm:complex->real)
                                (z:complex))
                                ==> (real_le:real->real->bool) (d:real)
                                    ((complex_norm:complex->real)
                                    ((poly:(complex)list->complex->complex)
                                     ((CONS:complex->(complex)list->(complex)list)
                                      (a:complex)
                                     (t:(complex)list))
                                    (z:complex)))) [4];
    !(a:complex).
        ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) \/
        (EX:(complex->bool)->(complex)list->bool)
        (\(b:complex).
             ~((b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)))
        (t:(complex)list)
        ==> (!(d:real).
                 ?(r:real).
                     !(z:complex).
                         (real_le:real->real->bool) (r:real)
                         ((complex_norm:complex->real) (z:complex))
                         ==> (real_le:real->real->bool) (d:real)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (a:complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (h:complex)
                              (t:(complex)list)))
                             (z:complex)))) [5]
    proof
      let a be complex;
      (EX:(complex->bool)->(complex)list->bool)
      (\(b:complex).
           ~((b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)))
      (t:(complex)list)
      ==> ~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) \/
          (EX:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               ~((b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)))
          (t:(complex)list)
      ==> (!(d:real).
               ?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (a:complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list)))
                           (z:complex)))) [6]
      proof
        assume (EX:(complex->bool)->(complex)list->bool)
               (\(b:complex).
                    ~((b:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)))
               (t:(complex)list) [7];
        !(d:real).
            ?(r:real).
                !(z:complex).
                    (real_le:real->real->bool) (r:real)
                    ((complex_norm:complex->real) (z:complex))
                    ==> (real_le:real->real->bool) (d:real)
                        ((complex_norm:complex->real)
                        ((poly:(complex)list->complex->complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (a:complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (h:complex)
                         (t:(complex)list)))
                        (z:complex))) [8]
        proof
          let d be real;
          !(r:real).
              (!(z:complex).
                   (real_le:real->real->bool) (r:real)
                   ((complex_norm:complex->real) (z:complex))
                   ==> (real_le:real->real->bool)
                       ((real_add:real->real->real) (d:real)
                       ((complex_norm:complex->real) (a:complex)))
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t:(complex)list))
                       (z:complex))))
              ==> (?(r:real).
                       !(z:complex).
                           (real_le:real->real->bool) (r:real)
                           ((complex_norm:complex->real) (z:complex))
                           ==> (real_le:real->real->bool) (d:real)
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                ((CONS:complex->(complex)list->(complex)list)
                                 (a:complex)
                                ((CONS:complex->(complex)list->(complex)list)
                                 (h:complex)
                                (t:(complex)list)))
                               (z:complex)))) [9]
          proof
            let r be real;
            assume !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool)
                           ((real_add:real->real->real) (d:real)
                           ((complex_norm:complex->real) (a:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list))
                           (z:complex))) [10];
            !(z:complex).
                (real_le:real->real->bool)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                ((real_abs:real->real) (r:real)))
                ((complex_norm:complex->real) (z:complex))
                ==> (real_le:real->real->bool) (d:real)
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list)))
                    (z:complex))) [11]
            proof
              let z be complex;
              (real_le:real->real->bool)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_abs:real->real) (r:real)))
              ((complex_norm:complex->real) (z:complex))
              ==> (real_le:real->real->bool) (d:real)
                  ((complex_norm:complex->real)
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list)))
                  (z:complex))) [12]
              proof
                assume (real_le:real->real->bool)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_abs:real->real) (r:real)))
                       ((complex_norm:complex->real) (z:complex)) [13];
                (real_le:real->real->bool) (r:real)
                ((complex_norm:complex->real) (z:complex)) [14]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_ARITH (parse_term "&1 + abs(r) <= x ==> r <= x")]),7,10,13;
                (real_le:real->real->bool)
                ((real_add:real->real->real) (d:real)
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))) [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,10,13,14;
                (real_le:real->real->bool)
                ((real_add:real->real->real) (d:real)
                ((complex_norm:complex->real) (a:complex)))
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) [16]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID]),7,10,13,15;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((complex_norm:complex->real) (z:complex)) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_ARITH (parse_term "&1 + abs(r) <= x ==> &1 <= x")]),7,10,13;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((complex_norm:complex->real) (z:complex)) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POS]),7,10,13,17;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))
                ((real_mul:real->real->real)
                 ((complex_norm:complex->real) (z:complex))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),7,10,13,18;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),7,10,13,19;
                (real_le:real->real->bool)
                ((real_add:real->real->real) (d:real)
                ((complex_norm:complex->real) (a:complex)))
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,10,13,16,20;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_add:real->real->real) (d:real)
                    ((complex_norm:complex->real) (a:complex)))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((complex_norm:complex->real)
                    ((complex_mul:complex->complex->complex)
                     (z:complex)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    (z:complex)))) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_mul:real->real->real) ((real_of_num:num->real)1)\n((complex_norm:complex->real)\n((poly:(complex)list->complex->complex)\n ((CONS:complex->(complex)list->(complex)list) (h:complex) (t:(complex)list))\n(z:complex)))")),7,10,13,21;
                (real_le:real->real->bool)
                ((real_add:real->real->real) (d:real)
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex)))) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,10,13,22;
                (real_le:real->real->bool) (d:real)
                ((real_sub:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex))))
                ((complex_norm:complex->real) (a:complex))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUB_LADD]),7,10,13,23;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex))))
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((complex_add:complex->complex->complex)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex)))
                (a:complex))) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_LE_SUB_RADD; COMPLEX_NORM_TRIANGLE_SUB]),7,10,13;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex))))
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((complex_add:complex->complex->complex) (a:complex)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_ADD_SYM]),7,10,13,25;
                (real_le:real->real->bool) (d:real)
                ((real_sub:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex))))
                ((complex_norm:complex->real) (a:complex))) /\
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                 (z:complex))))
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((complex_add:complex->complex->complex) (a:complex)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,10,13,24,26;
                ?(y:real).
                    (real_le:real->real->bool) (d:real) (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((complex_norm:complex->real)
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    ((complex_mul:complex->complex->complex)
                     (z:complex)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    (z:complex))))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_sub:real->real->real)\n((complex_norm:complex->real)\n((complex_mul:complex->complex->complex) (z:complex)\n((poly:(complex)list->complex->complex)\n ((CONS:complex->(complex)list->(complex)list) (h:complex) (t:(complex)list))\n(z:complex))))\n((complex_norm:complex->real) (a:complex))")),7,10,13,27;
                (real_le:real->real->bool) (d:real)
                ((complex_norm:complex->real)
                ((complex_add:complex->complex->complex) (a:complex)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (h:complex)
                 (t:(complex)list))
                (z:complex))))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,10,13,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [poly]),7,10,13,29;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),7,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&1 + abs(r)")),7,10,11;
          (!(d:real).
               ?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list))
                           (z:complex))))
          ==> (?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (a:complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list)))
                           (z:complex)))) [30]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "r:real"))
     (SPEC
        (parse_term
           "(real_add:real->real->real) (d:real)\n((complex_norm:complex->real) (a:complex))")))),7,9;
          ((EX:(complex->bool)->(complex)list->bool)
           (\(b:complex).
                ~((b:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)))
           (t:(complex)list)
           ==> (!(d:real).
                    ?(r:real).
                        !(z:complex).
                            (real_le:real->real->bool) (r:real)
                            ((complex_norm:complex->real) (z:complex))
                            ==> (real_le:real->real->bool) (d:real)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 ((CONS:complex->(complex)list->(complex)list)
                                  (h:complex)
                                 (t:(complex)list))
                                (z:complex)))))
          ==> (?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (a:complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list)))
                           (z:complex)))) [31]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "h:complex")))),4,7,31;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,8;
      ~(EX:(complex->bool)->(complex)list->bool)
       (\(b:complex).
            ~((b:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)))
       (t:(complex)list)
      ==> ~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) \/
          (EX:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               ~((b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)))
          (t:(complex)list)
      ==> (!(d:real).
               ?(r:real).
                   !(z:complex).
                       (real_le:real->real->bool) (r:real)
                       ((complex_norm:complex->real) (z:complex))
                       ==> (real_le:real->real->bool) (d:real)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (a:complex)
                            ((CONS:complex->(complex)list->(complex)list)
                             (h:complex)
                            (t:(complex)list)))
                           (z:complex)))) [32]
      proof
        assume ~(EX:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     ~((b:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)))
                (t:(complex)list) [33];
        (ALL:(complex->bool)->(complex)list->bool)
        (\(x:complex).
             (x:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (t:(complex)list)
        ==> ~((h:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (!(d:real).
                 ?(r:real).
                     !(z:complex).
                         (real_le:real->real->bool) (r:real)
                         ((complex_norm:complex->real) (z:complex))
                         ==> (real_le:real->real->bool) (d:real)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (a:complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (h:complex)
                              (t:(complex)list)))
                             (z:complex)))) [34]
        proof
          assume (ALL:(complex->bool)->(complex)list->bool)
                 (\(x:complex).
                      (x:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
                 (t:(complex)list) [35];
          ~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (!(d:real).
                   ?(r:real).
                       !(z:complex).
                           (real_le:real->real->bool) (r:real)
                           ((complex_norm:complex->real) (z:complex))
                           ==> (real_le:real->real->bool) (d:real)
                               ((complex_norm:complex->real)
                               ((complex_add:complex->complex->complex)
                                (a:complex)
                               ((complex_mul:complex->complex->complex)
                                (z:complex)
                               (h:complex))))) [36]
          proof
            assume ~((h:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) [37];
            !(d:real).
                ?(r:real).
                    !(z:complex).
                        (real_le:real->real->bool) (r:real)
                        ((complex_norm:complex->real) (z:complex))
                        ==> (real_le:real->real->bool) (d:real)
                            ((complex_norm:complex->real)
                            ((complex_add:complex->complex->complex)
                             (a:complex)
                            ((complex_mul:complex->complex->complex)
                             (z:complex)
                            (h:complex)))) [38]
            proof
              let d be real;
              !(z:complex).
                  (real_le:real->real->bool)
                  ((real_div:real->real->real)
                   ((real_add:real->real->real)
                    ((real_abs:real->real) (d:real))
                   ((complex_norm:complex->real) (a:complex)))
                  ((complex_norm:complex->real) (h:complex)))
                  ((complex_norm:complex->real) (z:complex))
                  ==> (real_le:real->real->bool) (d:real)
                      ((complex_norm:complex->real)
                      ((complex_add:complex->complex->complex)
                       (a:complex)
                      ((complex_mul:complex->complex->complex)
                       (z:complex)
                      (h:complex)))) [39]
              proof
                let z be complex;
                (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                (h:complex)))
                ((real_add:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex)
                  ((complex_mul:complex->complex->complex) (z:complex)
                  (h:complex))
                 (a:complex)))
                ((complex_norm:complex->real) (a:complex))) [40]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [COMPLEX_NORM_TRIANGLE_SUB]),4,35,37;
                (real_le:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                (h:complex)))
                ((real_add:real->real->real)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex) (a:complex)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 (h:complex))))
                ((complex_norm:complex->real) (a:complex))) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_ADD_SYM]),4,35,37,40;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_abs:real->real) (d:real))
                ((complex_norm:complex->real) (a:complex)))
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex) (z:complex)
                (h:complex)))
                ==> (real_le:real->real->bool) (d:real)
                    ((complex_norm:complex->real)
                    ((complex_add:complex->complex->complex)
                     (a:complex)
                    ((complex_mul:complex->complex->complex)
                     (z:complex)
                    (h:complex)))) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "mzh <= mazh + ma ==> abs(d) + ma <= mzh ==> d <= mazh"))),4,35,37,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; COMPLEX_NORM_NZ; GSYM COMPLEX_NORM_MUL]),4,35,37,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_div:real->real->real)\n((real_add:real->real->real) ((real_abs:real->real) (d:real))\n((complex_norm:complex->real) (a:complex)))\n((complex_norm:complex->real) (h:complex))")),4,35,37,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:real")),4,35,37,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [poly; POLY_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),4,35,36;
        ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (!(d:real).
                 ?(r:real).
                     !(z:complex).
                         (real_le:real->real->bool) (r:real)
                         ((complex_norm:complex->real) (z:complex))
                         ==> (real_le:real->real->bool) (d:real)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (a:complex)
                              ((CONS:complex->(complex)list->(complex)list)
                               (h:complex)
                              (t:(complex)list)))
                             (z:complex)))) [43]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_EX])),4,33,34;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,33,43;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "EX (\\b. ~(b = Cx(&0))) t")),4,6,32;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EX]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence polynomial's modulus attains its minimum somewhere.                 *)
(* ------------------------------------------------------------------------- *)

let POLY_MINIMUM_MODULUS = Miz3_inline.prove
 (`!p. ?z. !w. norm(poly p z) <= norm(poly p w)`,
  ("@binding:Complex/fundamental.ml:414:4:POLY_MINIMUM_MODULUS:0", {miz|!(p:(complex)list).
    ?(z:complex).
        !(w:complex).
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex)))
            ((complex_norm:complex->real)
            ((poly:(complex)list->complex->complex) (p:(complex)list)
            (w:complex))) [1]
proof
  ?(z:complex).
      !(w:complex).
          (real_le:real->real->bool)
          ((complex_norm:complex->real)
          ((poly:(complex)list->complex->complex) [] (z:complex)))
          ((complex_norm:complex->real)
          ((poly:(complex)list->complex->complex) [] (w:complex))) [2]
    by REWRITE_TAC [poly; REAL_LE_REFL];
  !(h:complex) (t:(complex)list).
      (?(z:complex).
           !(w:complex).
               (real_le:real->real->bool)
               ((complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (z:complex)))
               ((complex_norm:complex->real)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (w:complex))))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   (z:complex)))
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   (w:complex)))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex))) [4];
    (EX:(complex->bool)->(complex)list->bool)
    (\(b:complex).
         ~((b:complex) = (Cx:real->complex) ((real_of_num:num->real)0)))
    (t:(complex)list)
    ==> (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (z:complex)))))
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (w:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (w:complex)))))) [5]
    proof
      assume (EX:(complex->bool)->(complex)list->bool)
             (\(b:complex).
                ~((b:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)))
             (t:(complex)list) [6];
      !(r:real).
          (!(z:complex).
               (real_le:real->real->bool) (r:real)
               ((complex_norm:complex->real) (z:complex))
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   ((Cx:real->complex) ((real_of_num:num->real)0))))
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   (z:complex))))
          ==> (?(z:complex).
                   !(w:complex).
                       (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((complex_add:complex->complex->complex)
                        (h:complex)
                       ((complex_mul:complex->complex->complex)
                        (z:complex)
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       (z:complex)))))
                       ((complex_norm:complex->real)
                       ((complex_add:complex->complex->complex)
                        (h:complex)
                       ((complex_mul:complex->complex->complex)
                        (w:complex)
                       ((poly:(complex)list->complex->complex)
                        (t:(complex)list)
                       (w:complex)))))) [7]
      proof
        let r be real;
        assume !(z:complex).
                   (real_le:real->real->bool) (r:real)
                   ((complex_norm:complex->real) (z:complex))
                   ==> (real_le:real->real->bool)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t:(complex)list))
                       ((Cx:real->complex) ((real_of_num:num->real)0))))
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t:(complex)list))
                       (z:complex))) [8];
        (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real) (w:complex))
                 ((real_abs:real->real) (r:real))
                 ==> (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (z:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (w:complex))))
        ==> (?(z:complex).
                 !(w:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (z:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (w:complex)))) [9] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [REAL_ARITH (parse_term "r <= z \\/ z <= abs(r)");
  REAL_LE_TRANS;
  COMPLEX_NORM_CX;
  REAL_ABS_NUM;
  REAL_ABS_POS]),4,6,8;
        (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real) (w:complex))
                 ((real_abs:real->real) (r:real))
                 ==> (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (z:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (h:complex)
                      (t:(complex)list))
                     (w:complex))))
        ==> (?(z:complex).
                 !(w:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((complex_add:complex->complex->complex)
                      (h:complex)
                     ((complex_mul:complex->complex->complex)
                      (z:complex)
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     (z:complex)))))
                     ((complex_norm:complex->real)
                     ((complex_add:complex->complex->complex)
                      (h:complex)
                     ((complex_mul:complex->complex->complex)
                      (w:complex)
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     (w:complex)))))) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 poly)]),4,6,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "CONS (h:complex) t"; parse_term "abs(r)"]
     POLY_MINIMUM_MODULUS_DISC)),4,6,8,10;
      (?(r:real).
           !(z:complex).
               (real_le:real->real->bool) (r:real)
               ((complex_norm:complex->real) (z:complex))
               ==> (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   ((Cx:real->complex) ((real_of_num:num->real)0))))
                   ((complex_norm:complex->real)
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                   (z:complex))))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (z:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))))
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (w:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex)))))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:real") ASSUME_TAC)),4,6,7;
      (!(d:real).
           ?(r:real).
               !(z:complex).
                   (real_le:real->real->bool) (r:real)
                   ((complex_norm:complex->real) (z:complex))
                   ==> (real_le:real->real->bool) (d:real)
                       ((complex_norm:complex->real)
                       ((poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t:(complex)list))
                       (z:complex))))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (z:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))))
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (w:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex)))))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "(complex_norm:complex->real)\n((poly:(complex)list->complex->complex)\n ((CONS:complex->(complex)list->(complex)list) (h:complex) (t:(complex)list))\n((Cx:real->complex) ((real_of_num:num->real)0)))")))),4,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "h:complex"))) (MATCH_MP POLY_INFINITY))),4,6,12;
    ~(EX:(complex->bool)->(complex)list->bool)
     (\(b:complex).
          ~((b:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)))
     (t:(complex)list)
    ==> (?(z:complex).
             !(w:complex).
                 (real_le:real->real->bool)
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (z:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (z:complex)))))
                 ((complex_norm:complex->real)
                 ((complex_add:complex->complex->complex) (h:complex)
                 ((complex_mul:complex->complex->complex) (w:complex)
                 ((poly:(complex)list->complex->complex)
                  (t:(complex)list)
                 (w:complex)))))) [13]
    proof
      assume ~(EX:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   ~((b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)))
              (t:(complex)list) [14];
      (!(x:complex).
           (poly:(complex)list->complex->complex) (t:(complex)list)
           (x:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (z:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))))
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (w:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex)))))) [15]
      proof
        assume !(x:complex).
                   (poly:(complex)list->complex->complex)
                   (t:(complex)list)
                   (x:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; REAL_LE_REFL]),4,14,16;
      (ALL:(complex->bool)->(complex)list->bool)
      (\(x:complex).
           (x:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list)
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (z:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))))
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (w:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex)))))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (MATCH_MP POLY_0))),4,14,15;
      (ALL:(complex->bool)->(complex)list->bool)
      (\(x:complex).
           ~(\(b:complex).
                 ~((b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)))
            (x:complex))
      (t:(complex)list)
      ==> (?(z:complex).
               !(w:complex).
                   (real_le:real->real->bool)
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (z:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (z:complex)))))
                   ((complex_norm:complex->real)
                   ((complex_add:complex->complex->complex) (h:complex)
                   ((complex_mul:complex->complex->complex) (w:complex)
                   ((poly:(complex)list->complex->complex)
                    (t:(complex)list)
                   (w:complex)))))) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),4,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EX]))),4,14,18;
    ?(z:complex).
        !(w:complex).
            (real_le:real->real->bool)
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex)))))
            ((complex_norm:complex->real)
            ((complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (w:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (w:complex))))) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "EX (\\b. ~(b = Cx(&0))) t")),4,5,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly; REAL_LE_REFL]),4,19;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Constant function (non-syntactic characterization).                       *)
(* ------------------------------------------------------------------------- *)

let constant = new_definition
  `constant f = !w z. f(w) = f(z)`;;

let NONCONSTANT_LENGTH = Miz3_inline.prove
 (`!p. ~constant(poly p) ==> 2 <= LENGTH p`,
  ("@binding:Complex/fundamental.ml:437:4:NONCONSTANT_LENGTH:0", {miz|!(p:(complex)list).
    ~(constant:(complex->complex)->bool)
     ((poly:(complex)list->complex->complex) (p:(complex)list))
    ==> 2 <= (LENGTH:(complex)list->num) (p:(complex)list) [1]
proof
  ~(!(w:complex) (z:complex).
        (poly:(complex)list->complex->complex) [] (w:complex) =
        (poly:(complex)list->complex->complex) [] (z:complex))
  ==> 2 <= (LENGTH:(complex)list->num) [] [2] by REWRITE_TAC [poly];
  !(h:complex) (t:(complex)list).
      (~(!(w:complex) (z:complex).
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (w:complex) =
             (poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))
       ==> 2 <= (LENGTH:(complex)list->num) (t:(complex)list))
      ==> ~(!(w:complex) (z:complex).
                (poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
                (w:complex) =
                (poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list))
                (z:complex))
      ==> 2 <=
          (LENGTH:(complex)list->num)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~(!(w:complex) (z:complex).
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (w:complex) =
                 (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (z:complex))
           ==> 2 <= (LENGTH:(complex)list->num) (t:(complex)list) [4];
    (t:(complex)list) = []
    ==> (!(w:complex) (z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (w:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0))) =
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((Cx:real->complex) ((real_of_num:num->real)0)))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_MUL_RZERO]),4;
    ~(!(w:complex) (z:complex).
          (complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (w:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (w:complex))) =
          (complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (z:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (z:complex))))
    ==> ~((LENGTH:(complex)list->num) (t:(complex)list) = 0) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a"); LENGTH_EQ_NIL; poly]),4,5;
    ~(!(w:complex) (z:complex).
          (complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (w:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (w:complex))) =
          (complex_add:complex->complex->complex) (h:complex)
          ((complex_mul:complex->complex->complex) (z:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (z:complex))))
    ==> 2 <=
        (LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; ARITH_RULE (parse_term "2 <= SUC n <=> ~(n = 0)")]),4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly]),4,7;
  !(p:(complex)list).
      ~(!(w:complex) (z:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (w:complex) =
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex))
      ==> 2 <= (LENGTH:(complex)list->num) (p:(complex)list) [8]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [constant]),8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Decomposition of polynomial, skipping zero coefficients after the first.  *)
(* ------------------------------------------------------------------------- *)

let POLY_DECOMPOSE_LEMMA = Miz3_inline.prove
 (`!p. ~(!z. ~(z = Cx(&0)) ==> (poly p z = Cx(&0)))
       ==> ?k a q. ~(a = Cx(&0)) /\
                   (SUC(LENGTH q + k) = LENGTH p) /\
                   !z. poly p z = z pow k * poly (CONS a q) z`,
  ("@binding:Complex/fundamental.ml:449:4:POLY_DECOMPOSE_LEMMA:0", {miz|!(p:(complex)list).
    ~(!(z:complex).
          ~((z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (SUC:num->num)
             ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
             (LENGTH:(complex)list->num) (p:(complex)list) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  (p:(complex)list)
                  (z:complex) =
                  (complex_mul:complex->complex->complex)
                  ((complex_pow:complex->num->complex) (z:complex)
                  (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex)))) [1]
proof
  ~(!(z:complex).
        ~((z:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (poly:(complex)list->complex->complex) [] (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
  ==> (?(k:num) (a:complex) (q:(complex)list).
           ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
           (SUC:num->num)
           ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
           (LENGTH:(complex)list->num) [] /\
           (!(z:complex).
                (poly:(complex)list->complex->complex) [] (z:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_pow:complex->num->complex) (z:complex)
                (k:num))
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (a:complex)
                 (q:(complex)list))
                (z:complex)))) [2] by REWRITE_TAC [poly];
  !(h:complex) (t:(complex)list).
      (~(!(z:complex).
             ~((z:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
             ==> (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (z:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
       ==> (?(k:num) (a:complex) (q:(complex)list).
                ~((a:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) /\
                (SUC:num->num)
                ((LENGTH:(complex)list->num) (q:(complex)list) +
                 (k:num)) =
                (LENGTH:(complex)list->num) (t:(complex)list) /\
                (!(z:complex).
                     (poly:(complex)list->complex->complex)
                     (t:(complex)list)
                     (z:complex) =
                     (complex_mul:complex->complex->complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (k:num))
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (a:complex)
                      (q:(complex)list))
                     (z:complex)))))
      ==> ~(!(z:complex).
                ~((z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
                ==> (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_pow:complex->num->complex) (z:complex)
                    (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex)))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~(!(z:complex).
                 ~((z:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
                 ==> (poly:(complex)list->complex->complex)
                     (t:(complex)list)
                     (z:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
           ==> (?(k:num) (a:complex) (q:(complex)list).
                    ~((a:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)) /\
                    (SUC:num->num)
                    ((LENGTH:(complex)list->num) (q:(complex)list) +
                     (k:num)) =
                    (LENGTH:(complex)list->num) (t:(complex)list) /\
                    (!(z:complex).
                         (poly:(complex)list->complex->complex)
                         (t:(complex)list)
                         (z:complex) =
                         (complex_mul:complex->complex->complex)
                         ((complex_pow:complex->num->complex)
                          (z:complex)
                         (k:num))
                         ((poly:(complex)list->complex->complex)
                          ((CONS:complex->(complex)list->(complex)list)
                           (a:complex)
                          (q:(complex)list))
                         (z:complex)))) [4];
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> ~(!(z:complex).
              ~((z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
              ==> (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (SUC:num->num)
             ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
             (LENGTH:(complex)list->num)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list)) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (complex_mul:complex->complex->complex)
                  ((complex_pow:complex->num->complex) (z:complex)
                  (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex)))) [5]
    proof
      assume (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0) [6];
      !(q:(complex)list) (k:num) (a:complex).
          (!(z:complex).
               (poly:(complex)list->complex->complex) (t:(complex)list)
               (z:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (k:num))
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (a:complex)
                (q:(complex)list))
               (z:complex)))
          ==> (SUC:num->num)
              ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
              (LENGTH:(complex)list->num) (t:(complex)list)
          ==> ~((a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (?(k:num) (a:complex) (q:(complex)list).
                   ~((a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
                   (SUC:num->num)
                   ((LENGTH:(complex)list->num) (q:(complex)list) +
                    (k:num)) =
                   (LENGTH:(complex)list->num)
                   ((CONS:complex->(complex)list->(complex)list)
                    ((Cx:real->complex) ((real_of_num:num->real)0))
                   (t:(complex)list)) /\
                   (!(z:complex).
                        (poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         ((Cx:real->complex)
                         ((real_of_num:num->real)0))
                        (t:(complex)list))
                        (z:complex) =
                        (complex_mul:complex->complex->complex)
                        ((complex_pow:complex->num->complex)
                         (z:complex)
                        (k:num))
                        ((poly:(complex)list->complex->complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (a:complex)
                         (q:(complex)list))
                        (z:complex)))) [7]
      proof
        let q be (complex)list;
        let k be num;
        let a be complex;
        assume !(z:complex).
                   (poly:(complex)list->complex->complex)
                   (t:(complex)list)
                   (z:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_pow:complex->num->complex) (z:complex)
                   (k:num))
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (a:complex)
                    (q:(complex)list))
                   (z:complex)) [8];
        assume (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num) (t:(complex)list) [9];
        assume ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [10];
        !(z:complex).
            (complex_add:complex->complex->complex)
            ((Cx:real->complex) ((real_of_num:num->real)0))
            ((complex_mul:complex->complex->complex) (z:complex)
            ((complex_mul:complex->complex->complex)
             ((complex_pow:complex->num->complex) (z:complex) (k:num))
            ((complex_add:complex->complex->complex) (a:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (z:complex)))))) =
            (complex_mul:complex->complex->complex)
            ((complex_pow:complex->num->complex) (z:complex)
            ((SUC:num->num) (k:num)))
            ((complex_add:complex->complex->complex) (a:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (z:complex)))) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_ADD_LID; complex_pow; GSYM COMPLEX_MUL_ASSOC]),4,6,10,9,8;
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (SUC:num->num)
        ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num) + 1) =
        (LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        (t:(complex)list)) /\
        (!(z:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list)
              ((Cx:real->complex) ((real_of_num:num->real)0))
             (t:(complex)list))
             (z:complex) =
             (complex_mul:complex->complex->complex)
             ((complex_pow:complex->num->complex) (z:complex)
             ((k:num) + 1))
             ((poly:(complex)list->complex->complex)
              ((CONS:complex->(complex)list->(complex)list) (a:complex)
              (q:(complex)list))
             (z:complex))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly; LENGTH; GSYM ADD1; ADD_CLAUSES]),4,6,10,9,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "k + 1"; parse_term "a:complex"; parse_term "q:complex list"]),4,6,10,9,8,12;
      (?(k:num) (a:complex) (q:(complex)list).
           ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
           (SUC:num->num)
           ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
           (LENGTH:(complex)list->num) (t:(complex)list) /\
           (!(z:complex).
                (poly:(complex)list->complex->complex)
                (t:(complex)list)
                (z:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_pow:complex->num->complex) (z:complex)
                (k:num))
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (a:complex)
                 (q:(complex)list))
                (z:complex))))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                ((Cx:real->complex) ((real_of_num:num->real)0))
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     ((Cx:real->complex) ((real_of_num:num->real)0))
                    (t:(complex)list))
                    (z:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_pow:complex->num->complex) (z:complex)
                    (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex)))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k:num")
     (X_CHOOSE_THEN (parse_term "a:complex")
        (X_CHOOSE_THEN (parse_term "q:complex list") STRIP_ASSUME_TAC)))),4,6,7;
      ~(!(z:complex).
            ~((z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (poly:(complex)list->complex->complex)
                (t:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                ((Cx:real->complex) ((real_of_num:num->real)0))
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     ((Cx:real->complex) ((real_of_num:num->real)0))
                    (t:(complex)list))
                    (z:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_pow:complex->num->complex) (z:complex)
                    (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex)))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,6,13;
      ~(!(z:complex).
            ~((z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (complex_add:complex->complex->complex) (h:complex)
                ((complex_mul:complex->complex->complex) (z:complex)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                (z:complex))) =
                (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (complex_mul:complex->complex->complex)
                    ((complex_pow:complex->num->complex) (z:complex)
                    (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex)))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [COMPLEX_ADD_LID; COMPLEX_ENTIRE]),4,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [poly]),4,6,15;
    ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(!(z:complex).
              ~((z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
              ==> (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (SUC:num->num)
             ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
             (LENGTH:(complex)list->num)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list)) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (complex_mul:complex->complex->complex)
                  ((complex_pow:complex->num->complex) (z:complex)
                  (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex)))) [16]
    proof
      assume ~((h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [17];
      ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
      (SUC:num->num)
      ((LENGTH:(complex)list->num) (t:(complex)list) + 0) =
      (LENGTH:(complex)list->num)
      ((CONS:complex->(complex)list->(complex)list) (h:complex)
      (t:(complex)list)) /\
      (!(z:complex).
           (poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list))
           (z:complex) =
           (complex_mul:complex->complex->complex)
           ((complex_pow:complex->num->complex) (z:complex) 0)
           ((poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))
           (z:complex))) [18]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [complex_pow; COMPLEX_MUL_LID; ADD_CLAUSES; LENGTH]),4,17;
      ?(k:num) (a:complex) (q:(complex)list).
          ~((a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (SUC:num->num)
          ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
          (LENGTH:(complex)list->num)
          ((CONS:complex->(complex)list->(complex)list) (h:complex)
          (t:(complex)list)) /\
          (!(z:complex).
               (poly:(complex)list->complex->complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))
               (z:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (k:num))
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (a:complex)
                (q:(complex)list))
               (z:complex))) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "0"; parse_term "h:complex"; parse_term "t:complex list"]),4,17,18;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,17,19;
    ~(!(z:complex).
          ~((z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (poly:(complex)list->complex->complex)
              ((CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list))
              (z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (SUC:num->num)
             ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
             (LENGTH:(complex)list->num)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list)) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (complex_mul:complex->complex->complex)
                  ((complex_pow:complex->num->complex) (z:complex)
                  (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex)))) [20]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "h = Cx(&0)")),4,5,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,20;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_DECOMPOSE = Miz3_inline.prove
 (`!p. ~constant(poly p)
       ==> ?k a q. ~(a = Cx(&0)) /\ ~(k = 0) /\
                   (LENGTH q + k + 1 = LENGTH p) /\
                   !z. poly p z = poly p (Cx(&0)) +
                                  z pow k * poly (CONS a q) z`,
  ("@binding:Complex/fundamental.ml:468:4:POLY_DECOMPOSE:0", {miz|!(p:(complex)list).
    ~(constant:(complex->complex)->bool)
     ((poly:(complex)list->complex->complex) (p:(complex)list))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             ~((k:num) = 0) /\
             (LENGTH:(complex)list->num) (q:(complex)list) +
             (k:num) +
             1 =
             (LENGTH:(complex)list->num) (p:(complex)list) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  (p:(complex)list)
                  (z:complex) =
                  (complex_add:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   (p:(complex)list)
                  ((Cx:real->complex) ((real_of_num:num->real)0)))
                  ((complex_mul:complex->complex->complex)
                   ((complex_pow:complex->num->complex) (z:complex)
                   (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex))))) [1]
proof
  ~(constant:(complex->complex)->bool)
   ((poly:(complex)list->complex->complex) [])
  ==> (?(k:num) (a:complex) (q:(complex)list).
           ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
           ~((k:num) = 0) /\
           (LENGTH:(complex)list->num) (q:(complex)list) + (k:num) + 1 =
           (LENGTH:(complex)list->num) [] /\
           (!(z:complex).
                (poly:(complex)list->complex->complex) [] (z:complex) =
                (complex_add:complex->complex->complex)
                ((poly:(complex)list->complex->complex) []
                ((Cx:real->complex) ((real_of_num:num->real)0)))
                ((complex_mul:complex->complex->complex)
                 ((complex_pow:complex->num->complex) (z:complex)
                 (k:num))
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (a:complex)
                 (q:(complex)list))
                (z:complex))))) [2] by REWRITE_TAC [constant; poly];
  !(h:complex) (t:(complex)list).
      (~(constant:(complex->complex)->bool)
        ((poly:(complex)list->complex->complex) (t:(complex)list))
       ==> (?(k:num) (a:complex) (q:(complex)list).
                ~((a:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) /\
                ~((k:num) = 0) /\
                (LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num) +
                1 =
                (LENGTH:(complex)list->num) (t:(complex)list) /\
                (!(z:complex).
                     (poly:(complex)list->complex->complex)
                     (t:(complex)list)
                     (z:complex) =
                     (complex_add:complex->complex->complex)
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     ((Cx:real->complex) ((real_of_num:num->real)0)))
                     ((complex_mul:complex->complex->complex)
                      ((complex_pow:complex->num->complex) (z:complex)
                      (k:num))
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (a:complex)
                      (q:(complex)list))
                     (z:complex))))))
      ==> ~(constant:(complex->complex)->bool)
           ((poly:(complex)list->complex->complex)
           ((CONS:complex->(complex)list->(complex)list) (h:complex)
           (t:(complex)list)))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               ~((k:num) = 0) /\
               (LENGTH:(complex)list->num) (q:(complex)list) +
               (k:num) +
               1 =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (complex_add:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    ((Cx:real->complex) ((real_of_num:num->real)0)))
                    ((complex_mul:complex->complex->complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex))))) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~(constant:(complex->complex)->bool)
            ((poly:(complex)list->complex->complex) (t:(complex)list))
           ==> (?(k:num) (a:complex) (q:(complex)list).
                    ~((a:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)) /\
                    ~((k:num) = 0) /\
                    (LENGTH:(complex)list->num) (q:(complex)list) +
                    (k:num) +
                    1 =
                    (LENGTH:(complex)list->num) (t:(complex)list) /\
                    (!(z:complex).
                         (poly:(complex)list->complex->complex)
                         (t:(complex)list)
                         (z:complex) =
                         (complex_add:complex->complex->complex)
                         ((poly:(complex)list->complex->complex)
                          (t:(complex)list)
                         ((Cx:real->complex)
                         ((real_of_num:num->real)0)))
                         ((complex_mul:complex->complex->complex)
                          ((complex_pow:complex->num->complex)
                           (z:complex)
                          (k:num))
                         ((poly:(complex)list->complex->complex)
                          ((CONS:complex->(complex)list->(complex)list)
                           (a:complex)
                          (q:(complex)list))
                         (z:complex))))) [4];
    ~(constant:(complex->complex)->bool)
     ((poly:(complex)list->complex->complex)
     ((CONS:complex->(complex)list->(complex)list) (h:complex)
     (t:(complex)list)))
    ==> (?(k:num) (a:complex) (q:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             ~((k:num) = 0) /\
             (LENGTH:(complex)list->num) (q:(complex)list) +
             (k:num) +
             1 =
             (LENGTH:(complex)list->num)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list)) /\
             (!(z:complex).
                  (poly:(complex)list->complex->complex)
                  ((CONS:complex->(complex)list->(complex)list)
                   (h:complex)
                  (t:(complex)list))
                  (z:complex) =
                  (complex_add:complex->complex->complex)
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list))
                  ((Cx:real->complex) ((real_of_num:num->real)0)))
                  ((complex_mul:complex->complex->complex)
                   ((complex_pow:complex->num->complex) (z:complex)
                   (k:num))
                  ((poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (a:complex)
                   (q:(complex)list))
                  (z:complex))))) [5]
    proof
      assume ~(constant:(complex->complex)->bool)
             ((poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))) [6];
      (!(z:complex).
           ~((z:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
           ==> (poly:(complex)list->complex->complex) (t:(complex)list)
               (z:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
      ==> (!(w:complex) (z:complex).
               (complex_mul:complex->complex->complex) (w:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (w:complex)) =
               (complex_mul:complex->complex->complex) (z:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (z:complex))) [7]
        from SIMP_TAC [TAUT (parse_term "~a ==> b <=> a \\/ b"); GSYM COMPLEX_ENTIRE];
      ~(!(w:complex) (z:complex).
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (w:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (w:complex))) =
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (t:(complex)list)
            (z:complex))))
      ==> ~(!(z:complex).
                ~((z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
                ==> (poly:(complex)list->complex->complex)
                    (t:(complex)list)
                    (z:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [8] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [TAUT (parse_term "~b ==> ~a <=> a ==> b"); COMPLEX_EQ_ADD_LCANCEL]),7;
      ~(constant:(complex->complex)->bool)
       ((poly:(complex)list->complex->complex)
       ((CONS:complex->(complex)list->(complex)list) (h:complex)
       (t:(complex)list)))
      ==> ~(!(z:complex).
                ~((z:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
                ==> (poly:(complex)list->complex->complex)
                    (t:(complex)list)
                    (z:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [constant; poly]),8;
      ~(!(z:complex).
            ~((z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (poly:(complex)list->complex->complex)
                (t:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,9;
      !(q:(complex)list) (k:num) (a:complex).
          (!(z:complex).
               (poly:(complex)list->complex->complex) (t:(complex)list)
               (z:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (z:complex)
               (k:num))
               ((poly:(complex)list->complex->complex)
                ((CONS:complex->(complex)list->(complex)list)
                 (a:complex)
                (q:(complex)list))
               (z:complex)))
          ==> (SUC:num->num)
              ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
              (LENGTH:(complex)list->num) (t:(complex)list)
          ==> ~((a:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (?(k:num) (a:complex) (q:(complex)list).
                   ~((a:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) /\
                   ~((k:num) = 0) /\
                   (LENGTH:(complex)list->num) (q:(complex)list) +
                   (k:num) +
                   1 =
                   (LENGTH:(complex)list->num)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list)) /\
                   (!(z:complex).
                        (poly:(complex)list->complex->complex)
                        ((CONS:complex->(complex)list->(complex)list)
                         (h:complex)
                        (t:(complex)list))
                        (z:complex) =
                        (complex_add:complex->complex->complex)
                        ((poly:(complex)list->complex->complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (h:complex)
                         (t:(complex)list))
                        ((Cx:real->complex) ((real_of_num:num->real)0)))
                        ((complex_mul:complex->complex->complex)
                         ((complex_pow:complex->num->complex)
                          (z:complex)
                         (k:num))
                        ((poly:(complex)list->complex->complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (a:complex)
                         (q:(complex)list))
                        (z:complex))))) [11]
      proof
        let q be (complex)list;
        let k be num;
        let a be complex;
        assume !(z:complex).
                   (poly:(complex)list->complex->complex)
                   (t:(complex)list)
                   (z:complex) =
                   (complex_mul:complex->complex->complex)
                   ((complex_pow:complex->num->complex) (z:complex)
                   (k:num))
                   ((poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (a:complex)
                    (q:(complex)list))
                   (z:complex)) [12];
        assume (SUC:num->num)
               ((LENGTH:(complex)list->num) (q:(complex)list) +
                (k:num)) =
               (LENGTH:(complex)list->num) (t:(complex)list) [13];
        assume ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [14];
        !(z:complex).
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((complex_mul:complex->complex->complex)
             ((complex_pow:complex->num->complex) (z:complex) (k:num))
            ((complex_add:complex->complex->complex) (a:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (z:complex)))))) =
            (complex_add:complex->complex->complex) (h:complex)
            ((complex_mul:complex->complex->complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((complex_pow:complex->num->complex) (z:complex) (k:num)))
            ((complex_add:complex->complex->complex) (a:complex)
            ((complex_mul:complex->complex->complex) (z:complex)
            ((poly:(complex)list->complex->complex) (q:(complex)list)
            (z:complex))))) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC]),6,14,13,12;
        !(z:complex).
            (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))
            (z:complex) =
            (complex_add:complex->complex->complex)
            ((poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))
            ((Cx:real->complex) ((real_of_num:num->real)0)))
            ((complex_mul:complex->complex->complex)
             ((complex_pow:complex->num->complex) (z:complex)
             ((SUC:num->num) (k:num)))
            ((poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (a:complex)
             (q:(complex)list))
            (z:complex))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [poly; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; complex_pow]),6,14,13,12,15;
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        ~((SUC:num->num) (k:num) = 0) /\
        (LENGTH:(complex)list->num) (q:(complex)list) +
        (SUC:num->num) (k:num) +
        1 =
        (LENGTH:(complex)list->num)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)) /\
        (!(z:complex).
             (poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))
             (z:complex) =
             (complex_add:complex->complex->complex)
             ((poly:(complex)list->complex->complex)
              ((CONS:complex->(complex)list->(complex)list) (h:complex)
              (t:(complex)list))
             ((Cx:real->complex) ((real_of_num:num->real)0)))
             ((complex_mul:complex->complex->complex)
              ((complex_pow:complex->num->complex) (z:complex)
              ((SUC:num->num) (k:num)))
             ((poly:(complex)list->complex->complex)
              ((CONS:complex->(complex)list->(complex)list) (a:complex)
              (q:(complex)list))
             (z:complex)))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; GSYM ADD1; LENGTH; NOT_SUC]),6,14,13,12,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "SUC k"; parse_term "a:complex"; parse_term "q:complex list"]),6,14,13,12,17;
      (?(k:num) (a:complex) (q:(complex)list).
           ~((a:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) /\
           (SUC:num->num)
           ((LENGTH:(complex)list->num) (q:(complex)list) + (k:num)) =
           (LENGTH:(complex)list->num) (t:(complex)list) /\
           (!(z:complex).
                (poly:(complex)list->complex->complex)
                (t:(complex)list)
                (z:complex) =
                (complex_mul:complex->complex->complex)
                ((complex_pow:complex->num->complex) (z:complex)
                (k:num))
                ((poly:(complex)list->complex->complex)
                 ((CONS:complex->(complex)list->(complex)list)
                  (a:complex)
                 (q:(complex)list))
                (z:complex))))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               ~((k:num) = 0) /\
               (LENGTH:(complex)list->num) (q:(complex)list) +
               (k:num) +
               1 =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (complex_add:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    ((Cx:real->complex) ((real_of_num:num->real)0)))
                    ((complex_mul:complex->complex->complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex))))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k:num")
     (X_CHOOSE_THEN (parse_term "a:complex")
        (X_CHOOSE_THEN (parse_term "q:complex list") STRIP_ASSUME_TAC)))),6,11;
      (~(!(z:complex).
             ~((z:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
             ==> (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (z:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
       ==> (?(k:num) (a:complex) (q:(complex)list).
                ~((a:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) /\
                (SUC:num->num)
                ((LENGTH:(complex)list->num) (q:(complex)list) +
                 (k:num)) =
                (LENGTH:(complex)list->num) (t:(complex)list) /\
                (!(z:complex).
                     (poly:(complex)list->complex->complex)
                     (t:(complex)list)
                     (z:complex) =
                     (complex_mul:complex->complex->complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (k:num))
                     ((poly:(complex)list->complex->complex)
                      ((CONS:complex->(complex)list->(complex)list)
                       (a:complex)
                      (q:(complex)list))
                     (z:complex)))))
      ==> (?(k:num) (a:complex) (q:(complex)list).
               ~((a:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) /\
               ~((k:num) = 0) /\
               (LENGTH:(complex)list->num) (q:(complex)list) +
               (k:num) +
               1 =
               (LENGTH:(complex)list->num)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list)) /\
               (!(z:complex).
                    (poly:(complex)list->complex->complex)
                    ((CONS:complex->(complex)list->(complex)list)
                     (h:complex)
                    (t:(complex)list))
                    (z:complex) =
                    (complex_add:complex->complex->complex)
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (h:complex)
                     (t:(complex)list))
                    ((Cx:real->complex) ((real_of_num:num->real)0)))
                    ((complex_mul:complex->complex->complex)
                     ((complex_pow:complex->num->complex) (z:complex)
                     (k:num))
                    ((poly:(complex)list->complex->complex)
                     ((CONS:complex->(complex)list->(complex)list)
                      (a:complex)
                     (q:(complex)list))
                    (z:complex))))) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),6,10,18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "t:complex list") POLY_DECOMPOSE_LEMMA)),6,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let POLY_REPLICATE_APPEND = Miz3_inline.prove
 (`!n p x. poly (APPEND (REPLICATE n (Cx(&0))) p) x = x pow n * poly p x`,
  ("@binding:Complex/fundamental.ml:487:4:POLY_REPLICATE_APPEND:0", {miz|!(n:num) (p:(complex)list) (x:complex).
    (poly:(complex)list->complex->complex)
    ((APPEND:(complex)list->(complex)list->(complex)list)
     ((REPLICATE:num->complex->(complex)list) (n:num)
     ((Cx:real->complex) ((real_of_num:num->real)0)))
    (p:(complex)list))
    (x:complex) =
    (complex_mul:complex->complex->complex)
    ((complex_pow:complex->num->complex) (x:complex) (n:num))
    ((poly:(complex)list->complex->complex) (p:(complex)list)
    (x:complex)) [1]
proof
  !(p:(complex)list) (x:complex).
      (poly:(complex)list->complex->complex)
      ((APPEND:(complex)list->(complex)list->(complex)list)
       ((REPLICATE:num->complex->(complex)list) 0
       ((Cx:real->complex) ((real_of_num:num->real)0)))
      (p:(complex)list))
      (x:complex) =
      (complex_mul:complex->complex->complex)
      ((complex_pow:complex->num->complex) (x:complex) 0)
      ((poly:(complex)list->complex->complex) (p:(complex)list)
      (x:complex)) [2]
    by REWRITE_TAC [REPLICATE; APPEND; complex_pow; COMPLEX_MUL_LID];
  !(n:num).
      (!(p:(complex)list) (x:complex).
           (poly:(complex)list->complex->complex)
           ((APPEND:(complex)list->(complex)list->(complex)list)
            ((REPLICATE:num->complex->(complex)list) (n:num)
            ((Cx:real->complex) ((real_of_num:num->real)0)))
           (p:(complex)list))
           (x:complex) =
           (complex_mul:complex->complex->complex)
           ((complex_pow:complex->num->complex) (x:complex) (n:num))
           ((poly:(complex)list->complex->complex) (p:(complex)list)
           (x:complex)))
      ==> (!(p:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((APPEND:(complex)list->(complex)list->(complex)list)
                ((REPLICATE:num->complex->(complex)list)
                 ((SUC:num->num) (n:num))
                ((Cx:real->complex) ((real_of_num:num->real)0)))
               (p:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (x:complex)
               ((SUC:num->num) (n:num)))
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex))) [3]
  proof
    let n be num;
    assume !(p:(complex)list) (x:complex).
               (poly:(complex)list->complex->complex)
               ((APPEND:(complex)list->(complex)list->(complex)list)
                ((REPLICATE:num->complex->(complex)list) (n:num)
                ((Cx:real->complex) ((real_of_num:num->real)0)))
               (p:(complex)list))
               (x:complex) =
               (complex_mul:complex->complex->complex)
               ((complex_pow:complex->num->complex) (x:complex)
               (n:num))
               ((poly:(complex)list->complex->complex)
                (p:(complex)list)
               (x:complex)) [4];
    !(p:(complex)list) (x:complex).
        (complex_mul:complex->complex->complex) (x:complex)
        ((complex_mul:complex->complex->complex)
         ((complex_pow:complex->num->complex) (x:complex) (n:num))
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex))) =
        (complex_mul:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((complex_pow:complex->num->complex) (x:complex) (n:num)))
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [COMPLEX_MUL_ASSOC]),4;
    !(p:(complex)list) (x:complex).
        (poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list)
         ((Cx:real->complex) ((real_of_num:num->real)0))
        ((APPEND:(complex)list->(complex)list->(complex)list)
         ((REPLICATE:num->complex->(complex)list) (n:num)
         ((Cx:real->complex) ((real_of_num:num->real)0)))
        (p:(complex)list)))
        (x:complex) =
        (complex_mul:complex->complex->complex)
        ((complex_mul:complex->complex->complex) (x:complex)
        ((complex_pow:complex->num->complex) (x:complex) (n:num)))
        ((poly:(complex)list->complex->complex) (p:(complex)list)
        (x:complex)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly; COMPLEX_ADD_LID]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REPLICATE; APPEND; complex_pow; COMPLEX_MUL_LID]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fundamental theorem.                                                      *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_THEOREM_OF_ALGEBRA = Miz3_inline.prove
 (`!p. ~constant(poly p) ==> ?z. poly p z = Cx(&0)`,
  ("@binding:Complex/fundamental.ml:497:4:FUNDAMENTAL_THEOREM_OF_ALGEBRA:0", {miz|!(p:(complex)list).
    ~(constant:(complex->complex)->bool)
     ((poly:(complex)list->complex->complex) (p:(complex)list))
    ==> (?(z:complex).
          (poly:(complex)list->complex->complex) (p:(complex)list)
          (z:complex) =
          (Cx:real->complex) ((real_of_num:num->real)0)) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> 
           (!(p:(complex)list).
            (LENGTH:(complex)list->num) (p:(complex)list) = (m:num) /\
            ~
            (constant:(complex->complex)->bool)
            ((poly:(complex)list->complex->complex) (p:(complex)list))
            ==> 
            (?(z:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))))
      ==> (!(p:(complex)list).
            (LENGTH:(complex)list->num) (p:(complex)list) = (n:num) /\
            ~
            (constant:(complex->complex)->bool)
            ((poly:(complex)list->complex->complex) (p:(complex)list))
            ==> 
            (?(z:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(p:(complex)list).
              (LENGTH:(complex)list->num) (p:(complex)list) = (m:num) /\
              ~
              (constant:(complex->complex)->bool)
              (
              (poly:(complex)list->complex->complex)
              (p:(complex)list))
              ==> 
              (?(z:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))))
    ==> (!(p:(complex)list).
             (LENGTH:(complex)list->num) (p:(complex)list) = (n:num) /\
             ~(constant:(complex->complex)->bool)
              (
              (poly:(complex)list->complex->complex)
              (p:(complex)list))
             ==> 
             (?(z:complex).
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (z:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(p:(complex)list).
                         (LENGTH:(complex)list->num) (p:(complex)list) =
                         (m:num) /\
                         ~
                         (constant:(complex->complex)->bool)
                         (
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list))
                         ==> 
                         (?(z:complex).
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (z:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))) [4];
      !(p:(complex)list).
          (LENGTH:(complex)list->num) (p:(complex)list) = (n:num) /\
          ~(constant:(complex->complex)->bool)
           ((poly:(complex)list->complex->complex) (p:(complex)list))
          ==> (?(z:complex).
                (poly:(complex)list->complex->complex)
                (p:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)) [5]
      proof
        let p be (complex)list;
        ~(constant:(complex->complex)->bool)
         ((poly:(complex)list->complex->complex) (p:(complex)list))
        ==> (LENGTH:(complex)list->num) (p:(complex)list) = (n:num)
        ==> (?(z:complex).
                 (poly:(complex)list->complex->complex)
                 (p:(complex)list)
                 (z:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0)) [6]
        proof
          assume ~(constant:(complex->complex)->bool)
                  ((poly:(complex)list->complex->complex)
                  (p:(complex)list)) [7];
          assume (LENGTH:(complex)list->num) (p:(complex)list) =
                 (n:num) [8];
          2 <= (n:num)
          ==> (?(z:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (z:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) [9]
          proof
            assume 2 <= (n:num) [10];
            !(c:complex).
                (!(w:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (c:complex)))
                     ((complex_norm:complex->real)
                     ((poly:(complex)list->complex->complex)
                      (p:(complex)list)
                     (w:complex))))
                ==> (?(z:complex).
                      (poly:(complex)list->complex->complex)
                      (p:(complex)list)
                      (z:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0)) [11]
            proof
              let c be complex;
              assume !(w:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (c:complex)))
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (p:(complex)list)
                         (w:complex))) [12];
              (poly:(complex)list->complex->complex) (p:(complex)list)
              (c:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0)
              ==> (?(z:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (z:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) [13]
              proof
                assume (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (c:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0) [14];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,8,7,10,12,14;
              ~((poly:(complex)list->complex->complex)
                (p:(complex)list)
                (c:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0))
              ==> (?(z:complex).
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       (z:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0)) [15]
              proof
                assume ~((poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (c:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) [16];
                !(q:(complex)list).
                    (LENGTH:(complex)list->num) (q:(complex)list) =
                    (LENGTH:(complex)list->num) (p:(complex)list) /\
                    (!(x:complex).
                         (poly:(complex)list->complex->complex)
                         (q:(complex)list)
                         (x:complex) =
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         ((complex_add:complex->complex->complex)
                          (c:complex)
                         (x:complex)))
                    ==> (?(z:complex).
                          (poly:(complex)list->complex->complex)
                          (p:(complex)list)
                          (z:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0)) [17]
                proof
                  let q be (complex)list;
                  (!(x:complex).
                       (poly:(complex)list->complex->complex)
                       (q:(complex)list)
                       (x:complex) =
                       (poly:(complex)list->complex->complex)
                       (p:(complex)list)
                       ((complex_add:complex->complex->complex)
                        (c:complex)
                       (x:complex)))
                  ==> ~((poly:(complex)list->complex->complex)
                        (p:(complex)list)
                        (c:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0))
                  ==> (!(w:complex).
                           (real_le:real->real->bool)
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (c:complex)))
                           ((complex_norm:complex->real)
                           ((poly:(complex)list->complex->complex)
                            (p:(complex)list)
                           (w:complex))))
                  ==> 2 <= (n:num)
                  ==> ~(constant:(complex->complex)->bool)
                       ((poly:(complex)list->complex->complex)
                       (p:(complex)list))
                  ==> (LENGTH:(complex)list->num) (q:(complex)list) =
                      (n:num)
                  ==> (?(z:complex).
                           (poly:(complex)list->complex->complex)
                           (p:(complex)list)
                           (z:complex) =
                           (Cx:real->complex)
                           ((real_of_num:num->real)0)) [18]
                  proof
                    assume !(x:complex).
                               (poly:(complex)list->complex->complex)
                               (q:(complex)list)
                               (x:complex) =
                               (poly:(complex)list->complex->complex)
                               (p:(complex)list)
                               ((complex_add:complex->complex->complex)
                                (c:complex)
                               (x:complex)) [19];
                    assume ~((poly:(complex)list->complex->complex)
                             (p:(complex)list)
                             (c:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)) [20];
                    assume !(w:complex).
                               (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (c:complex)))
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (w:complex))) [21];
                    assume 2 <= (n:num) [22];
                    assume ~(constant:(complex->complex)->bool)
                            ((poly:(complex)list->complex->complex)
                            (p:(complex)list)) [23];
                    assume (LENGTH:(complex)list->num)
                           (q:(complex)list) =
                           (n:num) [24];
                    !(z:complex).
                        (poly:(complex)list->complex->complex)
                        (q:(complex)list)
                        ((complex_sub:complex->complex->complex)
                         (z:complex)
                        (c:complex)) =
                        (poly:(complex)list->complex->complex)
                        (p:(complex)list)
                        (z:complex) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "(complex_add:complex->complex->complex) (a:complex)\n((complex_sub:complex->complex->complex) (x:complex) (a:complex)) =\n(x:complex)")]),4,24,22,21,20,19;
                    ~(constant:(complex->complex)->bool)
                     ((poly:(complex)list->complex->complex)
                     (p:(complex)list))
                    ==> ~(constant:(complex->complex)->bool)
                         ((poly:(complex)list->complex->complex)
                         (q:(complex)list)) [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!(z:complex).\n    (poly:(complex)list->complex->complex) (q:(complex)list)\n    ((complex_sub:complex->complex->complex) (z:complex) (c:complex)) =\n    (poly:(complex)list->complex->complex) (p:(complex)list) (z:complex)")
  (fun th -> MESON_TAC [th; constant])),4,24,22,21,20,19,25;
                    ~(constant:(complex->complex)->bool)
                     ((poly:(complex)list->complex->complex)
                     (q:(complex)list)) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(constant(poly p))")),4,24,23,22,21,20,19,26;
                    ~(constant:(complex->complex)->bool)
                     ((poly:(complex)list->complex->complex)
                     (q:(complex)list))
                    ==> (?(z:complex).
                             (poly:(complex)list->complex->complex)
                             (p:(complex)list)
                             (z:complex) =
                             (Cx:real->complex)
                             ((real_of_num:num->real)0)) [28]
                    proof
                      assume ~(constant:(complex->complex)->bool)
                              ((poly:(complex)list->complex->complex)
                              (q:(complex)list)) [29];
                      (poly:(complex)list->complex->complex)
                      (p:(complex)list)
                      (c:complex) =
                      (poly:(complex)list->complex->complex)
                      (q:(complex)list)
                      ((Cx:real->complex) ((real_of_num:num->real)0)) [30]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPLEX_ADD_RID]),4,24,23,22,21,20,19,29;
                      ~(constant:(complex->complex)->bool)
                       ((poly:(complex)list->complex->complex)
                       (q:(complex)list))
                      ==> (!(x:complex).
                               (poly:(complex)list->complex->complex)
                               (q:(complex)list)
                               (x:complex) =
                               (poly:(complex)list->complex->complex)
                               (p:(complex)list)
                               ((complex_add:complex->complex->complex)
                                (c:complex)
                               (x:complex)))
                      ==> ~((poly:(complex)list->complex->complex)
                            (q:(complex)list)
                            ((Cx:real->complex)
                            ((real_of_num:num->real)0)) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0))
                      ==> (!(w:complex).
                               (real_le:real->real->bool)
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (q:(complex)list)
                               ((Cx:real->complex)
                               ((real_of_num:num->real)0))))
                               ((complex_norm:complex->real)
                               ((poly:(complex)list->complex->complex)
                                (p:(complex)list)
                               (w:complex))))
                      ==> (?(z:complex).
                               (poly:(complex)list->complex->complex)
                               (p:(complex)list)
                               (z:complex) =
                               (Cx:real->complex)
                               ((real_of_num:num->real)0)) [31]
                      proof
                        assume ~(constant:(complex->complex)->bool)
                                ((poly:(complex)list->complex->complex)
                                (q:(complex)list)) [32];
                        assume !(x:complex).
                                   (poly:(complex)list->complex->complex)
                                   (q:(complex)list)
                                   (x:complex) =
                                   (poly:(complex)list->complex->complex)
                                   (p:(complex)list)
                                   ((complex_add:complex->complex->complex)
                                    (c:complex)
                                   (x:complex)) [33];
                        assume ~((poly:(complex)list->complex->complex)
                                 (q:(complex)list)
                                 ((Cx:real->complex)
                                 ((real_of_num:num->real)0)) =
                                 (Cx:real->complex)
                                 ((real_of_num:num->real)0)) [34];
                        assume !(w:complex).
                                   (real_le:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((poly:(complex)list->complex->complex)
                                    (q:(complex)list)
                                   ((Cx:real->complex)
                                   ((real_of_num:num->real)0))))
                                   ((complex_norm:complex->real)
                                   ((poly:(complex)list->complex->complex)
                                    (p:(complex)list)
                                   (w:complex))) [35];
                        !(w:complex).
                            (real_le:real->real->bool)
                            ((complex_norm:complex->real)
                            ((poly:(complex)list->complex->complex)
                             (q:(complex)list)
                            ((Cx:real->complex)
                            ((real_of_num:num->real)0))))
                            ((complex_norm:complex->real)
                            ((poly:(complex)list->complex->complex)
                             (q:(complex)list)
                            (w:complex))) [36]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,24,23,22,35,34,33,32;
                        !(a0:complex).
                            (poly:(complex)list->complex->complex)
                            (q:(complex)list)
                            ((Cx:real->complex)
                            ((real_of_num:num->real)0)) =
                            (a0:complex)
                            ==> (!(m:num).
                                  (m:num) < (n:num)
                                  ==> 
                                  (!(p:(complex)list).
                                  (LENGTH:(complex)list->num)
                                  (p:(complex)list) =
                                  (m:num) /\
                                  ~
                                  (constant:(complex->complex)->bool)
                                  (
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list))
                                  ==> 
                                  (?(z:complex).
                                  (poly:(complex)list->complex->complex)
                                  (p:(complex)list)
                                  (z:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0))))
                            ==> (LENGTH:(complex)list->num)
                                (q:(complex)list) =
                                (n:num)
                            ==> 2 <= (n:num)
                            ==> ~((a0:complex) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)0))
                            ==> (?(w:complex).
                                  (real_lt:real->real->bool)
                                  (
                                  (complex_norm:complex->real)
                                  (
                                  (poly:(complex)list->complex->complex)
                                  (q:(complex)list)
                                  (w:complex)))
                                  (
                                  (complex_norm:complex->real)
                                  (a0:complex))) [37]
                        proof
                          let a0 be complex;
                          assume (poly:(complex)list->complex->complex)
                                 (q:(complex)list)
                                 ((Cx:real->complex)
                                 ((real_of_num:num->real)0)) =
                                 (a0:complex) [38];
                          assume !(m:num).
                                     (m:num) < (n:num)
                                     ==> (!(p:(complex)list).
                                             (LENGTH:(complex)list->num)
                                             (p:(complex)list) =
                                             (m:num) /\
                                             ~
                                             (constant:(complex->complex)->bool)
                                             (
                                             (poly:(complex)list->complex->complex)
                                             (p:(complex)list))
                                             ==> 
                                             (?(z:complex).
                                             (poly:(complex)list->complex->complex)
                                             (p:(complex)list)
                                             (z:complex) =
                                             (Cx:real->complex)
                                             ((real_of_num:num->real)0))) [39];
                          assume (LENGTH:(complex)list->num)
                                 (q:(complex)list) =
                                 (n:num) [40];
                          assume 2 <= (n:num) [41];
                          assume ~((a0:complex) =
                                   (Cx:real->complex)
                                   ((real_of_num:num->real)0)) [42];
                          !(z:complex).
                              (poly:(complex)list->complex->complex)
                              (q:(complex)list)
                              (z:complex) =
                              (complex_mul:complex->complex->complex)
                              ((poly:(complex)list->complex->complex)
                               (q:(complex)list)
                              (z:complex))
                              ((complex_mul:complex->complex->complex)
                               (a0:complex)
                              ((complex_inv:complex->complex)
                              (a0:complex))) [43]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COMPLEX_MUL_RINV; COMPLEX_MUL_RID]),32,42,41,40,39,38;
                          !(z:complex).
                              (poly:(complex)list->complex->complex)
                              (q:(complex)list)
                              (z:complex) =
                              (complex_mul:complex->complex->complex)
                              ((complex_mul:complex->complex->complex)
                               ((complex_inv:complex->complex)
                               (a0:complex))
                              ((poly:(complex)list->complex->complex)
                               (q:(complex)list)
                              (z:complex)))
                              (a0:complex) [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (a:complex) (b:complex))\n(c:complex) =\n(complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (c:complex) (a:complex))")]),32,42,41,40,39,38,43;
                          !(z:complex).
                              (poly:(complex)list->complex->complex)
                              (q:(complex)list)
                              (z:complex) =
                              (complex_mul:complex->complex->complex)
                              ((poly:(complex)list->complex->complex)
                               ((MAP:(complex->complex)->(complex)list->(complex)list)
                                ((complex_mul:complex->complex->complex)
                                ((complex_inv:complex->complex)
                                (a0:complex)))
                               (q:(complex)list))
                              (z:complex))
                              (a0:complex) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [POLY_CMUL_MAP]),32,42,41,40,39,38,44;
                          (!(z:complex).
                               (poly:(complex)list->complex->complex)
                               (q:(complex)list)
                               (z:complex) =
                               (complex_mul:complex->complex->complex)
                               ((poly:(complex)list->complex->complex)
                                ((MAP:(complex->complex)->(complex)list->(complex)list)
                                 ((complex_mul:complex->complex->complex)
                                 ((complex_inv:complex->complex)
                                 (a0:complex)))
                                (q:(complex)list))
                               (z:complex))
                               (a0:complex))
                          ==> (?(w:complex).
                                   (real_lt:real->real->bool)
                                   ((complex_norm:complex->real)
                                   ((poly:(complex)list->complex->complex)
                                    (q:(complex)list)
                                   (w:complex)))
                                   ((complex_norm:complex->real)
                                   (a0:complex))) [46]
                          proof
                            assume !(z:complex).
                                       (poly:(complex)list->complex->complex)
                                       (q:(complex)list)
                                       (z:complex) =
                                       (complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        ((MAP:(complex->complex)->(complex)list->(complex)list)
                                         ((complex_mul:complex->complex->complex)
                                         ((complex_inv:complex->complex)
                                         (a0:complex)))
                                        (q:(complex)list))
                                       (z:complex))
                                       (a0:complex) [47];
                            !(r:(complex)list).
                                (MAP:(complex->complex)->(complex)list->(complex)list)
                                ((complex_mul:complex->complex->complex)
                                ((complex_inv:complex->complex)
                                (a0:complex)))
                                (q:(complex)list) =
                                (r:(complex)list)
                                ==> (!(z:complex).
                                      (poly:(complex)list->complex->complex)
                                      (q:(complex)list)
                                      (z:complex) =
                                      (complex_mul:complex->complex->complex)
                                      (
                                      (poly:(complex)list->complex->complex)
                                      (r:(complex)list)
                                      (z:complex))
                                      (a0:complex))
                                ==> (?(w:complex).
                                      (real_lt:real->real->bool)
                                      (
                                      (complex_norm:complex->real)
                                      (
                                      (poly:(complex)list->complex->complex)
                                      (q:(complex)list)
                                      (w:complex)))
                                      (
                                      (complex_norm:complex->real)
                                      (a0:complex))) [48]
                            proof
                              let r be (complex)list;
                              assume (MAP:(complex->complex)->(complex)list->(complex)list)
                                     ((complex_mul:complex->complex->complex)
                                     ((complex_inv:complex->complex)
                                     (a0:complex)))
                                     (q:(complex)list) =
                                     (r:(complex)list) [49];
                              assume !(z:complex).
                                         (poly:(complex)list->complex->complex)
                                         (q:(complex)list)
                                         (z:complex) =
                                         (complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (z:complex))
                                         (a0:complex) [50];
                              (LENGTH:(complex)list->num)
                              (q:(complex)list) =
                              (LENGTH:(complex)list->num)
                              ((MAP:(complex->complex)->(complex)list->(complex)list)
                               ((complex_mul:complex->complex->complex)
                               ((complex_inv:complex->complex)
                               (a0:complex)))
                              (q:(complex)list)) [51]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LENGTH_MAP]),32,42,41,40,39,38,50,49;
                              (LENGTH:(complex)list->num)
                              (q:(complex)list) =
                              (LENGTH:(complex)list->num)
                              (r:(complex)list) [52]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "r"),32,42,41,40,39,38,50,49,51;
                              (MAP:(complex->complex)->(complex)list->(complex)list)
                              ((complex_mul:complex->complex->complex)
                              ((complex_inv:complex->complex)
                              (a0:complex)))
                              (q:(complex)list) =
                              (r:(complex)list)
                              ==> (!(z:complex).
                                       (poly:(complex)list->complex->complex)
                                       (q:(complex)list)
                                       (z:complex) =
                                       (complex_mul:complex->complex->complex)
                                       ((poly:(complex)list->complex->complex)
                                        (r:(complex)list)
                                       (z:complex))
                                       (a0:complex))
                              ==> (poly:(complex)list->complex->complex)
                                  (q:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)) =
                                  (a0:complex)
                              ==> (!(m:num).
                                       (m:num) < (n:num)
                                       ==> 
                                       (!(p:(complex)list).
                                        (LENGTH:(complex)list->num)
                                        (p:(complex)list) =
                                        (m:num) /\
                                        ~
                                        (constant:(complex->complex)->bool)
                                        (
                                        (poly:(complex)list->complex->complex)
                                        (p:(complex)list))
                                        ==> 
                                        (?(z:complex).
                                        (poly:(complex)list->complex->complex)
                                        (p:(complex)list)
                                        (z:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0))))
                              ==> (LENGTH:(complex)list->num)
                                  (r:(complex)list) =
                                  (n:num)
                              ==> (?(w:complex).
                                       (real_lt:real->real->bool)
                                       ((complex_norm:complex->real)
                                       ((poly:(complex)list->complex->complex)
                                        (q:(complex)list)
                                       (w:complex)))
                                       ((complex_norm:complex->real)
                                       (a0:complex))) [53]
                              proof
                                assume (MAP:(complex->complex)->(complex)list->(complex)list)
                                       ((complex_mul:complex->complex->complex)
                                       ((complex_inv:complex->complex)
                                       (a0:complex)))
                                       (q:(complex)list) =
                                       (r:(complex)list) [54];
                                assume !(z:complex).
                                           (poly:(complex)list->complex->complex)
                                           (q:(complex)list)
                                           (z:complex) =
                                           (complex_mul:complex->complex->complex)
                                           ((poly:(complex)list->complex->complex)
                                            (r:(complex)list)
                                           (z:complex))
                                           (a0:complex) [55];
                                assume (poly:(complex)list->complex->complex)
                                       (q:(complex)list)
                                       ((Cx:real->complex)
                                       ((real_of_num:num->real)0)) =
                                       (a0:complex) [56];
                                assume !(m:num).
                                           (m:num) < (n:num)
                                           ==> (!(p:(complex)list).
                                                   (LENGTH:(complex)list->num)
                                                   (p:(complex)list) =
                                                   (m:num) /\
                                                   ~
                                                   (constant:(complex->complex)->bool)
                                                   (
                                                   (poly:(complex)list->complex->complex)
                                                   (p:(complex)list))
                                                   ==> 
                                                   (?(z:complex).
                                                   (poly:(complex)list->complex->complex)
                                                   (p:(complex)list)
                                                   (z:complex) =
                                                   (Cx:real->complex)
                                                   (
                                                   (real_of_num:num->real)0))) [57];
                                assume (LENGTH:(complex)list->num)
                                       (r:(complex)list) =
                                       (n:num) [58];
                                ~(constant:(complex->complex)->bool)
                                 ((poly:(complex)list->complex->complex)
                                 (q:(complex)list))
                                ==> ~(constant:(complex->complex)->bool)
                                     ((poly:(complex)list->complex->complex)
                                     (r:(complex)list)) [59]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [constant; COMPLEX_EQ_MUL_RCANCEL]),42,41,58,57,56,55,54;
                                ~(constant:(complex->complex)->bool)
                                 ((poly:(complex)list->complex->complex)
                                 (r:(complex)list)) [60]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~constant(poly q)")),32,42,41,58,57,56,55,54,59;
                                ~(constant:(complex->complex)->bool)
                                 ((poly:(complex)list->complex->complex)
                                 (r:(complex)list))
                                ==> (?(w:complex).
                                         (real_lt:real->real->bool)
                                         ((complex_norm:complex->real)
                                         ((poly:(complex)list->complex->complex)
                                          (q:(complex)list)
                                         (w:complex)))
                                         ((complex_norm:complex->real)
                                         (a0:complex))) [61]
                                proof
                                  assume ~(constant:(complex->complex)->bool)
                                          ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)) [62];
                                  (complex_mul:complex->complex->complex)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)1))
                                  (a0:complex) =
                                  (complex_mul:complex->complex->complex)
                                  ((poly:(complex)list->complex->complex)
                                   (r:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)))
                                  (a0:complex)
                                  ==> (poly:(complex)list->complex->complex)
                                      (r:(complex)list)
                                      ((Cx:real->complex)
                                      ((real_of_num:num->real)0)) =
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)1) [63]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [COMPLEX_EQ_MUL_RCANCEL]),32,42,41,58,57,56,54,62;
                                  (a0:complex) =
                                  (complex_mul:complex->complex->complex)
                                  ((poly:(complex)list->complex->complex)
                                   (r:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)))
                                  (a0:complex)
                                  ==> (poly:(complex)list->complex->complex)
                                      (r:(complex)list)
                                      ((Cx:real->complex)
                                      ((real_of_num:num->real)0)) =
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)1) [64]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM COMPLEX_MUL_LID]),32,42,41,58,57,56,54,62,63;
                                  (poly:(complex)list->complex->complex)
                                  (q:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)) =
                                  (complex_mul:complex->complex->complex)
                                  ((poly:(complex)list->complex->complex)
                                   (r:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)))
                                  (a0:complex)
                                  ==> (poly:(complex)list->complex->complex)
                                      (r:(complex)list)
                                      ((Cx:real->complex)
                                      ((real_of_num:num->real)0)) =
                                      (Cx:real->complex)
                                      ((real_of_num:num->real)1) [65]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,42,41,58,57,56,54,62,64;
                                  (poly:(complex)list->complex->complex)
                                  (r:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)1) [66]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "Cx(&0)")))),32,42,41,58,57,56,55,54,62,65;
                                  (poly:(complex)list->complex->complex)
                                  (r:(complex)list)
                                  ((Cx:real->complex)
                                  ((real_of_num:num->real)0)) =
                                  (Cx:real->complex)
                                  ((real_of_num:num->real)1)
                                  ==> (?(w:complex).
                                           (real_lt:real->real->bool)
                                           ((complex_norm:complex->real)
                                           ((poly:(complex)list->complex->complex)
                                            (q:(complex)list)
                                           (w:complex)))
                                           ((complex_norm:complex->real)
                                           (a0:complex))) [67]
                                  proof
                                    assume (poly:(complex)list->complex->complex)
                                           (r:(complex)list)
                                           ((Cx:real->complex)
                                           ((real_of_num:num->real)0)) =
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)1) [68];
                                    !(k:num) (a:complex) 
                                        (s:(complex)list).
                                        ~((a:complex) =
                                          (Cx:real->complex)
                                          ((real_of_num:num->real)0)) /\
                                        ~((k:num) = 0) /\
                                        (LENGTH:(complex)list->num)
                                        (s:(complex)list) +
                                        (k:num) +
                                        1 =
                                        (LENGTH:(complex)list->num)
                                        (r:(complex)list) /\
                                        (!(z:complex).
                                             (poly:(complex)list->complex->complex)
                                             (r:(complex)list)
                                             (z:complex) =
                                             (complex_add:complex->complex->complex)
                                             ((poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                             ((Cx:real->complex)
                                             ((real_of_num:num->real)0)))
                                             ((complex_mul:complex->complex->complex)
                                              (
                                              (complex_pow:complex->num->complex)
                                              (z:complex)
                                              (k:num))
                                             ((poly:(complex)list->complex->complex)
                                              (
                                              (CONS:complex->(complex)list->(complex)list)
                                              (a:complex)
                                              (s:(complex)list))
                                             (z:complex))))
                                        ==> (?(w:complex).
                                              (real_lt:real->real->bool)
                                              (
                                              (complex_norm:complex->real)
                                              (
                                              (poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                              (w:complex)))
                                              (
                                              (real_of_num:num->real)1)) [69]
                                    proof
                                      let k be num;
                                      let a be complex;
                                      let s be (complex)list;
                                      ~((a:complex) =
                                        (Cx:real->complex)
                                        ((real_of_num:num->real)0))
                                      ==> ~((k:num) = 0) /\
                                          (LENGTH:(complex)list->num)
                                          (s:(complex)list) +
                                          (k:num) +
                                          1 =
                                          (LENGTH:(complex)list->num)
                                          (r:(complex)list) /\
                                          (!(z:complex).
                                               (poly:(complex)list->complex->complex)
                                               (r:(complex)list)
                                               (z:complex) =
                                               (complex_add:complex->complex->complex)
                                               ((poly:(complex)list->complex->complex)
                                                (r:(complex)list)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)0)))
                                               ((complex_mul:complex->complex->complex)
                                                (
                                                (complex_pow:complex->num->complex)
                                                (z:complex)
                                                (k:num))
                                               ((poly:(complex)list->complex->complex)
                                                (
                                                (CONS:complex->(complex)list->(complex)list)
                                                (a:complex)
                                                (s:(complex)list))
                                               (z:complex))))
                                      ==> (?(w:complex).
                                               (real_lt:real->real->bool)
                                               ((complex_norm:complex->real)
                                               ((poly:(complex)list->complex->complex)
                                                (r:(complex)list)
                                               (w:complex)))
                                               ((real_of_num:num->real)1)) [70]
                                      proof
                                        assume ~((a:complex) =
                                                 (Cx:real->complex)
                                                 ((real_of_num:num->real)0)) [71];
                                        ~((k:num) = 0)
                                        ==> (LENGTH:(complex)list->num)
                                            (s:(complex)list) +
                                            (k:num) +
                                            1 =
                                            (LENGTH:(complex)list->num)
                                            (r:(complex)list) /\
                                            (!(z:complex).
                                                 (poly:(complex)list->complex->complex)
                                                 (r:(complex)list)
                                                 (z:complex) =
                                                 (complex_add:complex->complex->complex)
                                                 ((poly:(complex)list->complex->complex)
                                                  (r:(complex)list)
                                                 ((Cx:real->complex)
                                                 ((real_of_num:num->real)0)))
                                                 ((complex_mul:complex->complex->complex)
                                                  (
                                                  (complex_pow:complex->num->complex)
                                                  (z:complex)
                                                  (k:num))
                                                 ((poly:(complex)list->complex->complex)
                                                  (
                                                  (CONS:complex->(complex)list->(complex)list)
                                                  (a:complex)
                                                  (s:(complex)list))
                                                 (z:complex))))
                                        ==> (?(w:complex).
                                                 (real_lt:real->real->bool)
                                                 ((complex_norm:complex->real)
                                                 ((poly:(complex)list->complex->complex)
                                                  (r:(complex)list)
                                                 (w:complex)))
                                                 ((real_of_num:num->real)1)) [72]
                                        proof
                                          assume ~((k:num) = 0) [73];
                                          ~((k:num) = 0)
                                          ==> ~((a:complex) =
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)0))
                                          ==> ~((a0:complex) =
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)0))
                                          ==> 2 <= (n:num)
                                          ==> (LENGTH:(complex)list->num)
                                              (s:(complex)list) +
                                              (k:num) +
                                              1 =
                                              (n:num)
                                          ==> (!(z:complex).
                                                   (poly:(complex)list->complex->complex)
                                                   (r:(complex)list)
                                                   (z:complex) =
                                                   (complex_add:complex->complex->complex)
                                                   ((poly:(complex)list->complex->complex)
                                                    (r:(complex)list)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)0)))
                                                   ((complex_mul:complex->complex->complex)
                                                    (
                                                    (complex_pow:complex->num->complex)
                                                    (z:complex)
                                                    (k:num))
                                                   ((poly:(complex)list->complex->complex)
                                                    (
                                                    (CONS:complex->(complex)list->(complex)list)
                                                    (a:complex)
                                                    (s:(complex)list))
                                                   (z:complex))))
                                          ==> (?(w:complex).
                                                   (real_lt:real->real->bool)
                                                   ((complex_norm:complex->real)
                                                   ((poly:(complex)list->complex->complex)
                                                    (r:(complex)list)
                                                   (w:complex)))
                                                   ((real_of_num:num->real)1)) [74]
                                          proof
                                            assume ~((k:num) = 0) [75];
                                            assume ~((a:complex) =
                                                     (Cx:real->complex)
                                                     ((real_of_num:num->real)0)) [76];
                                            assume ~((a0:complex) =
                                                     (Cx:real->complex)
                                                     ((real_of_num:num->real)0)) [77];
                                            assume 2 <= (n:num) [78];
                                            assume (LENGTH:(complex)list->num)
                                                   (s:(complex)list) +
                                                   (k:num) +
                                                   1 =
                                                   (n:num) [79];
                                            (k:num) + 1 = (n:num)
                                            ==> (?(w:complex).
                                                     (real_lt:real->real->bool)
                                                     ((complex_norm:complex->real)
                                                     ((complex_add:complex->complex->complex)
                                                      (
                                                      (Cx:real->complex)
                                                      (
                                                      (real_of_num:num->real)1))
                                                     ((complex_mul:complex->complex->complex)
                                                      (
                                                      (complex_pow:complex->num->complex)
                                                      (w:complex)
                                                      (k:num))
                                                     ((poly:(complex)list->complex->complex)
                                                      (
                                                      (CONS:complex->(complex)list->(complex)list)
                                                      (a:complex)
                                                      (s:(complex)list))
                                                     (w:complex)))))
                                                     ((real_of_num:num->real)1)) [80]
                                            proof
                                              assume (k:num) + 1 =
                                                     (n:num) [81];
                                              ~((a:complex) =
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)0)) /\
                                              ~((k:num) = 0) [82]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),68,62,57,78,77,76,75,81;
                                              ?(w:complex).
                                                  (real_lt:real->real->bool)
                                                  ((complex_norm:complex->real)
                                                  ((complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   (a:complex)
                                                  ((complex_pow:complex->num->complex)
                                                   (w:complex)
                                                  (k:num)))))
                                                  ((real_of_num:num->real)1) [83]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REDUCE_POLY_SIMPLE),68,62,57,78,77,76,75,81,82;
                                              ?(w:complex).
                                                  (real_lt:real->real->bool)
                                                  ((complex_norm:complex->real)
                                                  ((complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   ((complex_pow:complex->num->complex)
                                                    (w:complex)
                                                   (k:num))
                                                  (a:complex))))
                                                  ((real_of_num:num->real)1) [84]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM]),68,62,57,78,77,76,75,81,83;
                                              ?(w:complex).
                                                  (real_lt:real->real->bool)
                                                  ((complex_norm:complex->real)
                                                  ((complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   ((complex_pow:complex->num->complex)
                                                    (w:complex)
                                                   (k:num))
                                                  ((poly:(complex)list->complex->complex)
                                                   [(a:complex)]
                                                  (w:complex)))))
                                                  ((real_of_num:num->real)1) [85]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [poly; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),68,62,57,78,77,76,75,81,84;
                                              (s:(complex)list) = []
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        ((real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        ((CONS:complex->(complex)list->(complex)list)
                                                         (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [86]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),68,62,57,78,77,76,75,81,85;
                                              (LENGTH:(complex)list->num)
                                              (s:(complex)list) +
                                              (k:num) +
                                              1 =
                                              (n:num)
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        ((real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        ((CONS:complex->(complex)list->(complex)list)
                                                         (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [87]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "(s + m = m) <=> (s = 0)"); LENGTH_EQ_NIL]),68,62,57,78,77,76,75,81,86;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "LENGTH(s:complex list) + k + 1 = n")),68,62,57,79,78,77,76,75,81,87;
                                            ~((k:num) + 1 = (n:num))
                                            ==> (?(w:complex).
                                                     (real_lt:real->real->bool)
                                                     ((complex_norm:complex->real)
                                                     ((complex_add:complex->complex->complex)
                                                      (
                                                      (Cx:real->complex)
                                                      (
                                                      (real_of_num:num->real)1))
                                                     ((complex_mul:complex->complex->complex)
                                                      (
                                                      (complex_pow:complex->num->complex)
                                                      (w:complex)
                                                      (k:num))
                                                     ((poly:(complex)list->complex->complex)
                                                      (
                                                      (CONS:complex->(complex)list->(complex)list)
                                                      (a:complex)
                                                      (s:(complex)list))
                                                     (w:complex)))))
                                                     ((real_of_num:num->real)1)) [88]
                                            proof
                                              assume ~((k:num) + 1 =
                                                       (n:num)) [89];
                                              (LENGTH:(complex)list->num)
                                              (s:(complex)list) +
                                              (k:num) +
                                              1 =
                                              (n:num)
                                              ==> ~((k:num) + 1 =
                                                    (n:num))
                                              ==> (k:num) + 1 < (n:num) [90]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),68,62,78,77,76,75;
                                              ~((k:num) + 1 = (n:num))
                                              ==> (k:num) + 1 < (n:num) [91]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "LENGTH(s:complex list) + k + 1 = n")),68,62,79,78,77,76,75,90;
                                              (k:num) + 1 < (n:num) [92]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k + 1 = n)")),68,62,79,78,77,76,75,89,91;
                                              ~((k:num) = 0)
                                              ==> (SUC:num->num)
                                                  ((k:num) - 1 +
                                                   (SUC:num->num) 0) =
                                                  (k:num) + 1 [93]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),68,62,79,78,77,76,89;
                                              (SUC:num->num)
                                              ((k:num) - 1 +
                                               (SUC:num->num) 0) =
                                              (k:num) + 1 [94]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k = 0)")),68,62,79,78,77,76,75,89,93;
                                              (LENGTH:(complex)list->num)
                                              ((CONS:complex->(complex)list->(complex)list)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)1))
                                              ((APPEND:(complex)list->(complex)list->(complex)list)
                                               ((REPLICATE:num->complex->(complex)list)
                                                ((k:num) - 1)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)0)))
                                              [(a:complex)])) =
                                              (k:num) + 1 [95]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; LENGTH_APPEND; LENGTH_REPLICATE]),68,62,79,78,77,76,75,89,94;
                                              ~((Cx:real->complex)
                                                ((real_of_num:num->real)1) =
                                                (Cx:real->complex)
                                                ((real_of_num:num->real)0)) [96]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]),68,62,79,78,77,76,75,89;
                                              ~((Cx:real->complex)
                                                ((real_of_num:num->real)1) =
                                                (complex_add:complex->complex->complex)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)1))
                                                ((complex_mul:complex->complex->complex)
                                                 ((complex_pow:complex->num->complex)
                                                  ((Cx:real->complex)
                                                  ((real_of_num:num->real)1))
                                                 ((k:num) - 1))
                                                (a:complex))) [97]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [COMPLEX_ENTIRE;
  COMPLEX_POW_ONE;
  SIMPLE_COMPLEX_ARITH
    (parse_term
       "((a:complex) =\n (complex_add:complex->complex->complex) (a:complex) (b:complex)) =\n(b:complex) =\n(Cx:real->complex) ((real_of_num:num->real)0)")]),68,62,79,78,77,76,75,89,96;
                                              (complex_add:complex->complex->complex)
                                              ((Cx:real->complex)
                                              ((real_of_num:num->real)1))
                                              ((complex_mul:complex->complex->complex)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)0))
                                              ((complex_mul:complex->complex->complex)
                                               ((complex_pow:complex->num->complex)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)0))
                                               ((k:num) - 1))
                                              (a:complex))) =
                                              (complex_add:complex->complex->complex)
                                              ((Cx:real->complex)
                                              ((real_of_num:num->real)1))
                                              ((complex_mul:complex->complex->complex)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)1))
                                              ((complex_mul:complex->complex->complex)
                                               ((complex_pow:complex->num->complex)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)1))
                                               ((k:num) - 1))
                                              (a:complex)))
                                              ==> (F:bool) [98]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]),68,62,79,78,77,76,75,89,97;
                                              ~(!(w:complex) 
                                                    (z:complex).
                                                    (complex_add:complex->complex->complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                    ((complex_mul:complex->complex->complex)
                                                     (w:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     ((complex_pow:complex->num->complex)
                                                      (w:complex)
                                                     ((k:num) - 1))
                                                    (a:complex))) =
                                                    (complex_add:complex->complex->complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                    ((complex_mul:complex->complex->complex)
                                                     (z:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     ((complex_pow:complex->num->complex)
                                                      (z:complex)
                                                     ((k:num) - 1))
                                                    (a:complex)))) [99]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "Cx(&0)"; parse_term "Cx(&1)"]))),68,62,79,78,77,76,75,89,98;
                                              ~(!(w:complex) 
                                                    (z:complex).
                                                    (complex_add:complex->complex->complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                    ((complex_mul:complex->complex->complex)
                                                     (w:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     ((complex_pow:complex->num->complex)
                                                      (w:complex)
                                                     ((k:num) - 1))
                                                    ((complex_add:complex->complex->complex)
                                                     (a:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     (w:complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)0)))))) =
                                                    (complex_add:complex->complex->complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                    ((complex_mul:complex->complex->complex)
                                                     (z:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     ((complex_pow:complex->num->complex)
                                                      (z:complex)
                                                     ((k:num) - 1))
                                                    ((complex_add:complex->complex->complex)
                                                     (a:complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     (z:complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)0))))))) [100]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),68,62,79,78,77,76,75,89,99;
                                              ~(constant:(complex->complex)->bool)
                                               ((poly:(complex)list->complex->complex)
                                               ((CONS:complex->(complex)list->(complex)list)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)1))
                                               ((APPEND:(complex)list->(complex)list->(complex)list)
                                                ((REPLICATE:num->complex->(complex)list)
                                                 ((k:num) - 1)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)0)))
                                               [(a:complex)]))) [101]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [constant; POLY_REPLICATE_APPEND; poly]),68,62,79,78,77,76,75,89,100;
                                              (LENGTH:(complex)list->num)
                                              ((CONS:complex->(complex)list->(complex)list)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)1))
                                              ((APPEND:(complex)list->(complex)list->(complex)list)
                                               ((REPLICATE:num->complex->(complex)list)
                                                ((k:num) - 1)
                                               ((Cx:real->complex)
                                               ((real_of_num:num->real)0)))
                                              [(a:complex)])) =
                                              (k:num) + 1 /\
                                              ~(constant:(complex->complex)->bool)
                                               ((poly:(complex)list->complex->complex)
                                               ((CONS:complex->(complex)list->(complex)list)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)1))
                                               ((APPEND:(complex)list->(complex)list->(complex)list)
                                                ((REPLICATE:num->complex->(complex)list)
                                                 ((k:num) - 1)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)0)))
                                               [(a:complex)]))) [102]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),68,62,79,78,77,76,75,89,95,101;
                                              !(w:complex).
                                                  (complex_add:complex->complex->complex)
                                                  ((Cx:real->complex)
                                                  ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   ((complex_pow:complex->num->complex)
                                                    (w:complex)
                                                   (k:num))
                                                  (a:complex)) =
                                                  (Cx:real->complex)
                                                  ((real_of_num:num->real)0)
                                                  ==> (?(w:complex).
                                                        (real_lt:real->real->bool)
                                                        (
                                                        (complex_norm:complex->real)
                                                        (
                                                        (complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                        (
                                                        (complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                        (
                                                        (complex_add:complex->complex->complex)
                                                        (a:complex)
                                                        (
                                                        (complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                        (
                                                        (poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                        (w:complex)))))))
                                                        (
                                                        (real_of_num:num->real)1)) [103]
                                              proof
                                                let w be complex;
                                                assume (complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         (w:complex)
                                                        (k:num))
                                                       (a:complex)) =
                                                       (Cx:real->complex)
                                                       ((real_of_num:num->real)0) [104];
                                                !(m:real).
                                                    (!(z:complex).
                                                         (real_le:real->real->bool)
                                                         ((complex_norm:complex->real)
                                                         (z:complex))
                                                         ((complex_norm:complex->real)
                                                         (w:complex))
                                                         ==> 
                                                         (real_le:real->real->bool)
                                                         ((complex_norm:complex->real)
                                                         ((poly:(complex)list->complex->complex)
                                                          (s:(complex)list)
                                                         (z:complex)))
                                                         (m:real))
                                                    ==> (real_lt:real->real->bool)
                                                        ((real_of_num:num->real)0)
                                                        (m:real)
                                                    ==> (?(w:complex).
                                                          (real_lt:real->real->bool)
                                                          (
                                                          (complex_norm:complex->real)
                                                          (
                                                          (complex_add:complex->complex->complex)
                                                          (
                                                          (Cx:real->complex)
                                                          (
                                                          (real_of_num:num->real)1))
                                                          (
                                                          (complex_mul:complex->complex->complex)
                                                          (
                                                          (complex_pow:complex->num->complex)
                                                          (w:complex)
                                                          (k:num))
                                                          (
                                                          (complex_add:complex->complex->complex)
                                                          (a:complex)
                                                          (
                                                          (complex_mul:complex->complex->complex)
                                                          (w:complex)
                                                          (
                                                          (poly:(complex)list->complex->complex)
                                                          (s:(complex)list)
                                                          (w:complex)))))))
                                                          (
                                                          (real_of_num:num->real)1)) [105]
                                                proof
                                                  let m be real;
                                                  assume !(z:complex).
                                                             (real_le:real->real->bool)
                                                             ((complex_norm:complex->real)
                                                             (z:complex))
                                                             ((complex_norm:complex->real)
                                                             (w:complex))
                                                             ==> (real_le:real->real->bool)
                                                                 ((complex_norm:complex->real)
                                                                 ((poly:(complex)list->complex->complex)
                                                                  (s:(complex)list)
                                                                 (z:complex)))
                                                                 (m:real) [106];
                                                  assume (real_lt:real->real->bool)
                                                         ((real_of_num:num->real)0)
                                                         (m:real) [107];
                                                  ~(0 = 0)
                                                  ==> ~((complex_add:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        ((real_of_num:num->real)1))
                                                        ((complex_mul:complex->complex->complex)
                                                         ((complex_pow:complex->num->complex)
                                                          ((Cx:real->complex)
                                                          ((real_of_num:num->real)0))
                                                         0)
                                                        (a:complex)) =
                                                        (Cx:real->complex)
                                                        ((real_of_num:num->real)0)) [108]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [complex_pow; COMPLEX_MUL_LZERO]),68,62,79,78,77,76,89,107,106;
                                                  !(k':num).
                                                      (~((k':num) = 0)
                                                       ==> ~((complex_add:complex->complex->complex)
                                                             ((Cx:real->complex)
                                                             ((real_of_num:num->real)1))
                                                             ((complex_mul:complex->complex->complex)
                                                              (
                                                              (complex_pow:complex->num->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)0))
                                                              (k':num))
                                                             (a:complex)) =
                                                             (Cx:real->complex)
                                                             ((real_of_num:num->real)0)))
                                                      ==> ~((SUC:num->num)
                                                            (k':num) =
                                                            0)
                                                      ==> ~((complex_add:complex->complex->complex)
                                                            ((Cx:real->complex)
                                                            ((real_of_num:num->real)1))
                                                            ((complex_mul:complex->complex->complex)
                                                             ((complex_pow:complex->num->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)0))
                                                             ((SUC:num->num)
                                                             (k':num)))
                                                            (a:complex)) =
                                                            (Cx:real->complex)
                                                            ((real_of_num:num->real)0)) [109]
                                                  proof
                                                    let k' be num;
                                                    assume ~((k':num) =
                                                             0)
                                                           ==> ~((complex_add:complex->complex->complex)
                                                                 ((Cx:real->complex)
                                                                 ((real_of_num:num->real)1))
                                                                 ((complex_mul:complex->complex->complex)
                                                                  ((complex_pow:complex->num->complex)
                                                                   ((Cx:real->complex)
                                                                   ((real_of_num:num->real)0))
                                                                  (k':num))
                                                                 (a:complex)) =
                                                                 (Cx:real->complex)
                                                                 ((real_of_num:num->real)0)) [110];
                                                    ~((SUC:num->num)
                                                      (k':num) =
                                                      0)
                                                    ==> ~((complex_add:complex->complex->complex)
                                                          ((Cx:real->complex)
                                                          ((real_of_num:num->real)1))
                                                          ((Cx:real->complex)
                                                          ((real_of_num:num->real)0)) =
                                                          (Cx:real->complex)
                                                          ((real_of_num:num->real)0)) [111]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_ADD_RID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]),68,62,79,78,77,76,89,107,106,110;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_pow; COMPLEX_MUL_LZERO]),68,62,79,78,77,76,89,107,106,110,111;
                                                  !(k:num).
                                                      ~((k:num) = 0)
                                                      ==> ~((complex_add:complex->complex->complex)
                                                            ((Cx:real->complex)
                                                            ((real_of_num:num->real)1))
                                                            ((complex_mul:complex->complex->complex)
                                                             ((complex_pow:complex->num->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)0))
                                                             (k:num))
                                                            (a:complex)) =
                                                            (Cx:real->complex)
                                                            ((real_of_num:num->real)0)) [112]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),68,62,79,78,77,76,89,107,106,108,109;
                                                  ~((k:num) = 0)
                                                  ==> ~((complex_add:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        ((real_of_num:num->real)1))
                                                        ((complex_mul:complex->complex->complex)
                                                         ((complex_pow:complex->num->complex)
                                                          ((Cx:real->complex)
                                                          ((real_of_num:num->real)0))
                                                         (k:num))
                                                        (a:complex)) =
                                                        (Cx:real->complex)
                                                        ((real_of_num:num->real)0)) [113]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),68,62,79,78,77,76,89,107,106,112;
                                                  ~((complex_add:complex->complex->complex)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                    ((complex_mul:complex->complex->complex)
                                                     ((complex_pow:complex->num->complex)
                                                      ((Cx:real->complex)
                                                      ((real_of_num:num->real)0))
                                                     (k:num))
                                                    (a:complex)) =
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)0)) [114]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k = 0)")),68,62,79,78,77,76,75,89,107,106,113;
                                                  (w:complex) =
                                                  (Cx:real->complex)
                                                  ((real_of_num:num->real)0)
                                                  ==> ~((complex_add:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        ((real_of_num:num->real)1))
                                                        ((complex_mul:complex->complex->complex)
                                                         ((complex_pow:complex->num->complex)
                                                          (w:complex)
                                                         (k:num))
                                                        (a:complex)) =
                                                        (Cx:real->complex)
                                                        ((real_of_num:num->real)0)) [115]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),68,62,79,78,77,76,75,89,107,106,114;
                                                  (complex_add:complex->complex->complex)
                                                  ((Cx:real->complex)
                                                  ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   ((complex_pow:complex->num->complex)
                                                    (w:complex)
                                                   (k:num))
                                                  (a:complex)) =
                                                  (Cx:real->complex)
                                                  ((real_of_num:num->real)0)
                                                  ==> ~((w:complex) =
                                                        (Cx:real->complex)
                                                        ((real_of_num:num->real)0)) [116]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> ~b <=> b ==> ~a")]),68,62,79,78,77,76,75,89,107,106,115;
                                                  ~((w:complex) =
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)0)) [117]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(complex_add:complex->complex->complex)\n((Cx:real->complex) ((real_of_num:num->real)1))\n((complex_mul:complex->complex->complex)\n ((complex_pow:complex->num->complex) (w:complex) (k:num))\n(a:complex)) =\n(Cx:real->complex) ((real_of_num:num->real)0)")),68,62,79,78,77,76,75,89,104,107,106,116;
                                                  ~((w:complex) =
                                                    (Cx:real->complex)
                                                    ((real_of_num:num->real)0))
                                                  ==> (?(w:complex).
                                                           (real_lt:real->real->bool)
                                                           ((complex_norm:complex->real)
                                                           ((complex_add:complex->complex->complex)
                                                            (
                                                            (Cx:real->complex)
                                                            (
                                                            (real_of_num:num->real)1))
                                                           ((complex_mul:complex->complex->complex)
                                                            (
                                                            (complex_pow:complex->num->complex)
                                                            (w:complex)
                                                            (k:num))
                                                           ((complex_add:complex->complex->complex)
                                                            (a:complex)
                                                           ((complex_mul:complex->complex->complex)
                                                            (w:complex)
                                                           ((poly:(complex)list->complex->complex)
                                                            (s:(complex)list)
                                                           (w:complex)))))))
                                                           ((real_of_num:num->real)1)) [118]
                                                  proof
                                                    assume ~((w:complex) =
                                                             (Cx:real->complex)
                                                             ((real_of_num:num->real)0)) [119];
                                                    !(t:real).
                                                        (real_lt:real->real->bool)
                                                        (t:real)
                                                        ((real_inv:real->real)
                                                        ((real_mul:real->real->real)
                                                         ((real_pow:real->num->real)
                                                          ((complex_norm:complex->real)
                                                          (w:complex))
                                                         ((k:num) + 1))
                                                        (m:real)))
                                                        ==> (real_lt:real->real->bool)
                                                            (t:real)
                                                            ((real_of_num:num->real)1)
                                                        ==> (real_lt:real->real->bool)
                                                            ((real_of_num:num->real)0)
                                                            (t:real)
                                                        ==> (?(w:complex).
                                                              (real_lt:real->real->bool)
                                                              (
                                                              (complex_norm:complex->real)
                                                              (
                                                              (complex_add:complex->complex->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)1))
                                                              (
                                                              (complex_mul:complex->complex->complex)
                                                              (
                                                              (complex_pow:complex->num->complex)
                                                              (w:complex)
                                                              (k:num))
                                                              (
                                                              (complex_add:complex->complex->complex)
                                                              (a:complex)
                                                              (
                                                              (complex_mul:complex->complex->complex)
                                                              (w:complex)
                                                              (
                                                              (poly:(complex)list->complex->complex)
                                                              (s:(complex)list)
                                                              (w:complex)))))))
                                                              (
                                                              (real_of_num:num->real)1)) [120]
                                                    proof
                                                      let t be real;
                                                      assume (real_lt:real->real->bool)
                                                             (t:real)
                                                             ((real_inv:real->real)
                                                             ((real_mul:real->real->real)
                                                              ((real_pow:real->num->real)
                                                               ((complex_norm:complex->real)
                                                               (w:complex))
                                                              ((k:num) +
                                                               1))
                                                             (m:real))) [121];
                                                      assume (real_lt:real->real->bool)
                                                             (t:real)
                                                             ((real_of_num:num->real)1) [122];
                                                      assume (real_lt:real->real->bool)
                                                             ((real_of_num:num->real)0)
                                                             (t:real) [123];
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((Cx:real->complex)
                                                      (t:real)))
                                                      ((real_of_num:num->real)1) [124]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [COMPLEX_NORM_CX;
  REAL_ARITH (parse_term "&0 < t /\\ t < &1 ==> abs(t) <= &1")]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121;
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((Cx:real->complex)
                                                      (t:real)))
                                                      ((real_of_num:num->real)1) /\
                                                      (real_le:real->real->bool)
                                                      ((real_of_num:num->real)0)
                                                      ((complex_norm:complex->real)
                                                      (w:complex)) [125]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POS]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,124;
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       (t:real)))
                                                      ((complex_norm:complex->real)
                                                      (w:complex)))
                                                      ((real_mul:real->real->real)
                                                       ((real_of_num:num->real)1)
                                                      ((complex_norm:complex->real)
                                                      (w:complex))) [126]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,125;
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       (t:real)))
                                                      ((complex_norm:complex->real)
                                                      (w:complex)))
                                                      ((complex_norm:complex->real)
                                                      (w:complex)) [127]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,126;
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))
                                                      ((complex_norm:complex->real)
                                                      (w:complex)) [128]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,127;
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))
                                                      (m:real) [129]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,128;
                                                      (real_le:real->real->bool)
                                                      ((real_of_num:num->real)0)
                                                      ((complex_norm:complex->real)
                                                      ((complex_pow:complex->num->complex)
                                                       (w:complex)
                                                      ((k:num) + 1))) /\
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))
                                                      (m:real) [130]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POS]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,129;
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real)) [131]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,130;
                                                      (real_le:real->real->bool)
                                                      ((real_of_num:num->real)0)
                                                      ((real_abs:real->real)
                                                      (t:real)) /\
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real)) [132]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,131;
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real))) [133]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,132;
                                                      (real_lt:real->real->bool)
                                                      ((real_abs:real->real)
                                                      (t:real))
                                                      ((real_div:real->real->real)
                                                       ((real_of_num:num->real)1)
                                                      ((real_mul:real->real->real)
                                                       ((real_pow:real->num->real)
                                                        ((complex_norm:complex->real)
                                                        (w:complex))
                                                       ((k:num) + 1))
                                                      (m:real))) [134]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [real_div;
  REAL_MUL_LID;
  REAL_ARITH (parse_term "&0 < t /\\ t < x ==> abs(t) < x")]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real)))
                                                      ((real_of_num:num->real)1) [135]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_LT_RDIV_EQ;
  REAL_LT_MUL;
  COMPLEX_NORM_POW;
  REAL_POW_LT;
  COMPLEX_NORM_NZ]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,134;
                                                      (real_le:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real))) /\
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      (m:real)))
                                                      ((real_of_num:num->real)1) [136]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,133,135;
                                                      ?(y:real).
                                                          (real_le:real->real->bool)
                                                          ((real_mul:real->real->real)
                                                           ((real_abs:real->real)
                                                           (t:real))
                                                          ((real_mul:real->real->real)
                                                           ((complex_norm:complex->real)
                                                           ((complex_pow:complex->num->complex)
                                                            (w:complex)
                                                           ((k:num) +
                                                            1)))
                                                          ((complex_norm:complex->real)
                                                          ((poly:(complex)list->complex->complex)
                                                           (s:(complex)list)
                                                          ((complex_mul:complex->complex->complex)
                                                           ((Cx:real->complex)
                                                           (t:real))
                                                          (w:complex))))))
                                                          (y:real) /\
                                                          (real_lt:real->real->bool)
                                                          (y:real)
                                                          ((real_of_num:num->real)1) [137]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_mul:real->real->real) ((real_abs:real->real) (t:real))\n((real_mul:real->real->real)\n ((complex_norm:complex->real)\n ((complex_pow:complex->num->complex) (w:complex) ((k:num) + 1)))\n(m:real))")),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,136;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       (t:real))
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((k:num) + 1)))
                                                      ((complex_norm:complex->real)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))
                                                      ((real_of_num:num->real)1) [138]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,137;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       ((SUC:num->num)
                                                       (k:num)))
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))
                                                      ((real_of_num:num->real)1) [139]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL; ADD1; COMPLEX_NORM_CX]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,138;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num)))
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))
                                                      ((real_of_num:num->real)1) [140]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 complex_pow)]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,139;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))
                                                      ((real_of_num:num->real)1) [141]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex) (a:complex)\n((complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex) (c:complex) (d:complex))) =\n(complex_mul:complex->complex->complex) (b:complex)\n((complex_mul:complex->complex->complex)\n ((complex_mul:complex->complex->complex) (c:complex) (a:complex))\n(d:complex))")]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,140;
                                                      (real_lt:real->real->bool)
                                                      ((real_of_num:num->real)0)
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) /\
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))
                                                      ((real_of_num:num->real)1) [142]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LT]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,141;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_mul:real->real->real)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num))
                                                      ((real_of_num:num->real)1)) [143]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,142;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) [144]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,143;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((real_abs:real->real)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) [145]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_LT_IMP_LE; REAL_POW_LE]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,144;
                                                      (real_lt:real->real->bool)
                                                      ((real_mul:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num))))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) [146]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,145;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) [147]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_NORM_MUL]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,146;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) /\
                                                      (real_le:real->real->bool)
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num))
                                                      ((real_of_num:num->real)1) [148]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_1_LE; REAL_LT_IMP_LE]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,147;
                                                      (real_le:real->real->bool)
                                                      ((real_of_num:num->real)0)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))) /\
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num)) /\
                                                      (real_le:real->real->bool)
                                                      ((real_pow:real->num->real)
                                                       (t:real)
                                                      (k:num))
                                                      ((real_of_num:num->real)1) [149]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POS]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,148;
                                                      (real_lt:real->real->bool)
                                                      ((real_add:real->real->real)
                                                       ((real_abs:real->real)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1)))))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))))
                                                      ((real_of_num:num->real)1) [150]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= x /\\ x < t /\\ t <= &1 ==> abs(&1 + t * --(&1)) + x < &1"))),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,149;
                                                      (real_lt:real->real->bool)
                                                      ((real_add:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1))))))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))))
                                                      ((real_of_num:num->real)1) [151]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,150;
                                                      (real_le:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1)))))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))))
                                                      ((real_add:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1))))))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))) /\
                                                      (real_lt:real->real->bool)
                                                      ((real_add:real->real->real)
                                                       ((complex_norm:complex->real)
                                                       ((Cx:real->complex)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1))))))
                                                      ((complex_norm:complex->real)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))))
                                                      ((real_of_num:num->real)1) [152]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_TRIANGLE]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,151;
                                                      ?(y:real).
                                                          (real_le:real->real->bool)
                                                          ((complex_norm:complex->real)
                                                          ((complex_add:complex->complex->complex)
                                                           ((Cx:real->complex)
                                                           ((real_add:real->real->real)
                                                            ((real_of_num:num->real)1)
                                                           ((real_mul:real->real->real)
                                                            ((real_pow:real->num->real)
                                                             (t:real)
                                                            (k:num))
                                                           ((real_neg:real->real)
                                                           ((real_of_num:num->real)1)))))
                                                          ((complex_mul:complex->complex->complex)
                                                           ((Cx:real->complex)
                                                           ((real_pow:real->num->real)
                                                            (t:real)
                                                           (k:num)))
                                                          ((complex_mul:complex->complex->complex)
                                                           ((complex_pow:complex->num->complex)
                                                            (w:complex)
                                                           (k:num))
                                                          ((complex_mul:complex->complex->complex)
                                                           ((Cx:real->complex)
                                                           (t:real))
                                                          ((complex_mul:complex->complex->complex)
                                                           (w:complex)
                                                          ((poly:(complex)list->complex->complex)
                                                           (s:(complex)list)
                                                          ((complex_mul:complex->complex->complex)
                                                           ((Cx:real->complex)
                                                           (t:real))
                                                          (w:complex)))))))))
                                                          (y:real) /\
                                                          (real_lt:real->real->bool)
                                                          (y:real)
                                                          ((real_of_num:num->real)1) [153]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_add:real->real->real)\n((complex_norm:complex->real)\n((Cx:real->complex)\n((real_add:real->real->real) ((real_of_num:num->real)1)\n((real_mul:real->real->real) ((real_pow:real->num->real) (t:real) (k:num))\n((real_neg:real->real) ((real_of_num:num->real)1))))))\n((complex_norm:complex->real)\n((complex_mul:complex->complex->complex)\n ((Cx:real->complex) ((real_pow:real->num->real) (t:real) (k:num)))\n((complex_mul:complex->complex->complex)\n ((complex_pow:complex->num->complex) (w:complex) (k:num))\n((complex_mul:complex->complex->complex) ((Cx:real->complex) (t:real))\n((complex_mul:complex->complex->complex) (w:complex)\n((poly:(complex)list->complex->complex) (s:(complex)list)\n((complex_mul:complex->complex->complex) ((Cx:real->complex) (t:real))\n(w:complex))))))))")),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,152;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_add:real->real->real)
                                                        ((real_of_num:num->real)1)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1)))))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex)))))))))
                                                      ((real_of_num:num->real)1) [154]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,153;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_mul:real->real->real)
                                                        ((real_pow:real->num->real)
                                                         (t:real)
                                                        (k:num))
                                                       ((real_neg:real->real)
                                                       ((real_of_num:num->real)1))))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_pow:real->num->real)
                                                        (t:real)
                                                       (k:num)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))))
                                                      ((real_of_num:num->real)1) [155]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_ASSOC; GSYM CX_ADD]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,154;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                      ((complex_add:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         ((Cx:real->complex)
                                                         (t:real))
                                                        (k:num))
                                                       ((complex_neg:complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        ((Cx:real->complex)
                                                        (t:real))
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))))
                                                      ((real_of_num:num->real)1) [156]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CX_NEG; GSYM CX_POW; GSYM CX_MUL]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,155;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                      ((complex_add:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         ((Cx:real->complex)
                                                         (t:real))
                                                        (k:num))
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         (w:complex)
                                                        (k:num))
                                                       (a:complex)))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        ((Cx:real->complex)
                                                        (t:real))
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      ((complex_mul:complex->complex->complex)
                                                       (w:complex)
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))))
                                                      ((real_of_num:num->real)1) [157]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP
        (SIMPLE_COMPLEX_ARITH
           (parse_term
              "(complex_add:complex->complex->complex) (a:complex) (w:complex) =\n(Cx:real->complex) ((real_of_num:num->real)0)\n==> (w:complex) = (complex_neg:complex->complex) (a:complex)"))))),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,156;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        ((complex_pow:complex->num->complex)
                                                         ((Cx:real->complex)
                                                         (t:real))
                                                        (k:num))
                                                       ((complex_pow:complex->num->complex)
                                                        (w:complex)
                                                       (k:num)))
                                                      ((complex_add:complex->complex->complex)
                                                       (a:complex)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        (t:real))
                                                       (w:complex))
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_of_num:num->real)1) [158]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_ADD_LDISTRIB; GSYM COMPLEX_MUL_ASSOC]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,157;
                                                      (real_lt:real->real->bool)
                                                      ((complex_norm:complex->real)
                                                      ((complex_add:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       ((real_of_num:num->real)1))
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_pow:complex->num->complex)
                                                        ((complex_mul:complex->complex->complex)
                                                         ((Cx:real->complex)
                                                         (t:real))
                                                        (w:complex))
                                                       (k:num))
                                                      ((complex_add:complex->complex->complex)
                                                       (a:complex)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        ((Cx:real->complex)
                                                        (t:real))
                                                       (w:complex))
                                                      ((poly:(complex)list->complex->complex)
                                                       (s:(complex)list)
                                                      ((complex_mul:complex->complex->complex)
                                                       ((Cx:real->complex)
                                                       (t:real))
                                                      (w:complex))))))))
                                                      ((real_of_num:num->real)1) [159]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_MUL]),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,158;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(complex_mul:complex->complex->complex) ((Cx:real->complex) (t:real))\n(w:complex)")),68,62,79,78,77,76,75,89,104,107,106,119,123,122,121,159;
                                                    (?(e:real).
                                                         (real_lt:real->real->bool)
                                                         ((real_of_num:num->real)0)
                                                         (e:real) /\
                                                         (real_lt:real->real->bool)
                                                         (e:real)
                                                         ((real_of_num:num->real)1) /\
                                                         (real_lt:real->real->bool)
                                                         (e:real)
                                                         ((real_inv:real->real)
                                                         ((real_mul:real->real->real)
                                                          ((real_pow:real->num->real)
                                                           ((complex_norm:complex->real)
                                                           (w:complex))
                                                          ((k:num) + 1))
                                                         (m:real))))
                                                    ==> (?(w:complex).
                                                             (real_lt:real->real->bool)
                                                             ((complex_norm:complex->real)
                                                             ((complex_add:complex->complex->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)1))
                                                             ((complex_mul:complex->complex->complex)
                                                              (
                                                              (complex_pow:complex->num->complex)
                                                              (w:complex)
                                                              (k:num))
                                                             ((complex_add:complex->complex->complex)
                                                              (a:complex)
                                                             ((complex_mul:complex->complex->complex)
                                                              (w:complex)
                                                             ((poly:(complex)list->complex->complex)
                                                              (s:(complex)list)
                                                             (w:complex)))))))
                                                             ((real_of_num:num->real)1)) [160]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real") STRIP_ASSUME_TAC)),68,62,79,78,77,76,75,89,104,107,106,119,120;
                                                    ((real_lt:real->real->bool)
                                                     ((real_of_num:num->real)0)
                                                     ((real_of_num:num->real)1) /\
                                                     (real_lt:real->real->bool)
                                                     ((real_of_num:num->real)0)
                                                     ((real_inv:real->real)
                                                     ((real_mul:real->real->real)
                                                      ((real_pow:real->num->real)
                                                       ((complex_norm:complex->real)
                                                       (w:complex))
                                                      ((k:num) + 1))
                                                     (m:real)))
                                                     ==> (?(e:real).
                                                              (real_lt:real->real->bool)
                                                              (
                                                              (real_of_num:num->real)0)
                                                              (e:real) /\
                                                              (real_lt:real->real->bool)
                                                              (e:real)
                                                              (
                                                              (real_of_num:num->real)1) /\
                                                              (real_lt:real->real->bool)
                                                              (e:real)
                                                              (
                                                              (real_inv:real->real)
                                                              (
                                                              (real_mul:real->real->real)
                                                              (
                                                              (real_pow:real->num->real)
                                                              (
                                                              (complex_norm:complex->real)
                                                              (w:complex))
                                                              ((k:num) +
                                                              1))
                                                              (m:real)))))
                                                    ==> (?(w:complex).
                                                             (real_lt:real->real->bool)
                                                             ((complex_norm:complex->real)
                                                             ((complex_add:complex->complex->complex)
                                                              (
                                                              (Cx:real->complex)
                                                              (
                                                              (real_of_num:num->real)1))
                                                             ((complex_mul:complex->complex->complex)
                                                              (
                                                              (complex_pow:complex->num->complex)
                                                              (w:complex)
                                                              (k:num))
                                                             ((complex_add:complex->complex->complex)
                                                              (a:complex)
                                                             ((complex_mul:complex->complex->complex)
                                                              (w:complex)
                                                             ((poly:(complex)list->complex->complex)
                                                              (s:(complex)list)
                                                             (w:complex)))))))
                                                             ((real_of_num:num->real)1)) [161]
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LT_01; REAL_LT_INV_EQ; REAL_LT_MUL; REAL_POW_LT; COMPLEX_NORM_NZ]),68,62,79,78,77,76,75,89,104,107,106,119,160;
                                                    ?(w:complex).
                                                        (real_lt:real->real->bool)
                                                        ((complex_norm:complex->real)
                                                        ((complex_add:complex->complex->complex)
                                                         ((Cx:real->complex)
                                                         ((real_of_num:num->real)1))
                                                        ((complex_mul:complex->complex->complex)
                                                         ((complex_pow:complex->num->complex)
                                                          (w:complex)
                                                         (k:num))
                                                        ((complex_add:complex->complex->complex)
                                                         (a:complex)
                                                        ((complex_mul:complex->complex->complex)
                                                         (w:complex)
                                                        ((poly:(complex)list->complex->complex)
                                                         (s:(complex)list)
                                                        (w:complex)))))))
                                                        ((real_of_num:num->real)1) [162] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "&1";
     parse_term
       "(real_inv:real->real)\n((real_mul:real->real->real)\n ((real_pow:real->num->real) ((complex_norm:complex->real) (w:complex))\n ((k:num) + 1))\n(m:real))"]
     REAL_DOWN2)),68,62,79,78,77,76,75,89,104,107,106,119,161;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),68,62,79,78,77,76,75,89,104,107,106,119,162;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(w = Cx(&0))") ASSUME_TAC),68,62,79,78,77,76,75,89,104,107,106,117,118;
                                                (?(m:real).
                                                     (real_lt:real->real->bool)
                                                     ((real_of_num:num->real)0)
                                                     (m:real) /\
                                                     (!(z:complex).
                                                          (real_le:real->real->bool)
                                                          (
                                                          (complex_norm:complex->real)
                                                          (z:complex))
                                                          (
                                                          (complex_norm:complex->real)
                                                          (w:complex))
                                                          ==> 
                                                          (real_le:real->real->bool)
                                                          (
                                                          (complex_norm:complex->real)
                                                          (
                                                          (poly:(complex)list->complex->complex)
                                                          (s:(complex)list)
                                                          (z:complex)))
                                                          (m:real)))
                                                ==> (?(w:complex).
                                                         (real_lt:real->real->bool)
                                                         ((complex_norm:complex->real)
                                                         ((complex_add:complex->complex->complex)
                                                          (
                                                          (Cx:real->complex)
                                                          (
                                                          (real_of_num:num->real)1))
                                                         ((complex_mul:complex->complex->complex)
                                                          (
                                                          (complex_pow:complex->num->complex)
                                                          (w:complex)
                                                          (k:num))
                                                         ((complex_add:complex->complex->complex)
                                                          (a:complex)
                                                         ((complex_mul:complex->complex->complex)
                                                          (w:complex)
                                                         ((poly:(complex)list->complex->complex)
                                                          (s:(complex)list)
                                                         (w:complex)))))))
                                                         ((real_of_num:num->real)1)) [163]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:real") STRIP_ASSUME_TAC)),68,62,79,78,77,76,75,89,104,105;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "s:complex list";
     parse_term "(complex_norm:complex->real) (w:complex)"] POLY_BOUND_EXISTS)),68,62,79,78,77,76,75,89,104,163;
                                              (?(z:complex).
                                                   (complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                   ((complex_mul:complex->complex->complex)
                                                    ((complex_pow:complex->num->complex)
                                                     (z:complex)
                                                    (k:num))
                                                   (a:complex)) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((complex_add:complex->complex->complex)
                                                        (a:complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                       (w:complex)))))))
                                                       ((real_of_num:num->real)1)) [164]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "w:complex"))),68,62,79,78,77,76,75,89,103;
                                              (?(z:complex).
                                                   (complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                   ((complex_mul:complex->complex->complex)
                                                    ((complex_pow:complex->num->complex)
                                                     (z:complex)
                                                    ((SUC:num->num)
                                                    ((k:num) - 1)))
                                                   (a:complex)) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((complex_add:complex->complex->complex)
                                                        (a:complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                       (w:complex)))))))
                                                       ((real_of_num:num->real)1)) [165]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(k = 0) ==> (SUC(k - 1) = k)")]),68,62,79,78,77,76,75,89,164;
                                              (?(z:complex).
                                                   (complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                   ((complex_mul:complex->complex->complex)
                                                    ((complex_mul:complex->complex->complex)
                                                     (z:complex)
                                                    ((complex_pow:complex->num->complex)
                                                     (z:complex)
                                                    ((k:num) - 1)))
                                                   (a:complex)) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((complex_add:complex->complex->complex)
                                                        (a:complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                       (w:complex)))))))
                                                       ((real_of_num:num->real)1)) [166]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 complex_pow)]),68,62,79,78,77,76,75,89,165;
                                              (?(z:complex).
                                                   (complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                   ((complex_mul:complex->complex->complex)
                                                    (z:complex)
                                                   ((complex_mul:complex->complex->complex)
                                                    ((complex_pow:complex->num->complex)
                                                     (z:complex)
                                                    ((k:num) - 1))
                                                   (a:complex))) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((complex_add:complex->complex->complex)
                                                        (a:complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                       (w:complex)))))))
                                                       ((real_of_num:num->real)1)) [167]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC COMPLEX_MUL_AC
     (parse_term
        "(complex_mul:complex->complex->complex) (a:complex)\n((complex_mul:complex->complex->complex) (b:complex) (c:complex)) =\n(complex_mul:complex->complex->complex)\n((complex_mul:complex->complex->complex) (a:complex) (b:complex))\n(c:complex)")]),68,62,79,78,77,76,75,89,166;
                                              (?(z:complex).
                                                   (complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                   ((complex_mul:complex->complex->complex)
                                                    (z:complex)
                                                   ((complex_mul:complex->complex->complex)
                                                    ((complex_pow:complex->num->complex)
                                                     (z:complex)
                                                    ((k:num) - 1))
                                                   ((complex_add:complex->complex->complex)
                                                    (a:complex)
                                                   ((complex_mul:complex->complex->complex)
                                                    (z:complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)0)))))) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((complex_add:complex->complex->complex)
                                                        (a:complex)
                                                       ((complex_mul:complex->complex->complex)
                                                        (w:complex)
                                                       ((poly:(complex)list->complex->complex)
                                                        (s:(complex)list)
                                                       (w:complex)))))))
                                                       ((real_of_num:num->real)1)) [168]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]),68,62,79,78,77,76,75,89,167;
                                              (?(z:complex).
                                                   (poly:(complex)list->complex->complex)
                                                   ((CONS:complex->(complex)list->(complex)list)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)1))
                                                   ((APPEND:(complex)list->(complex)list->(complex)list)
                                                    ((REPLICATE:num->complex->(complex)list)
                                                     ((k:num) - 1)
                                                    ((Cx:real->complex)
                                                    ((real_of_num:num->real)0)))
                                                   [(a:complex)]))
                                                   (z:complex) =
                                                   (Cx:real->complex)
                                                   ((real_of_num:num->real)0))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        (
                                                        (CONS:complex->(complex)list->(complex)list)
                                                        (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [169]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [constant; POLY_REPLICATE_APPEND; poly]),68,62,79,78,77,76,75,89,168;
                                              ((LENGTH:(complex)list->num)
                                               ((CONS:complex->(complex)list->(complex)list)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)1))
                                               ((APPEND:(complex)list->(complex)list->(complex)list)
                                                ((REPLICATE:num->complex->(complex)list)
                                                 ((k:num) - 1)
                                                ((Cx:real->complex)
                                                ((real_of_num:num->real)0)))
                                               [(a:complex)])) =
                                               (k:num) + 1 /\
                                               ~(constant:(complex->complex)->bool)
                                                ((poly:(complex)list->complex->complex)
                                                ((CONS:complex->(complex)list->(complex)list)
                                                 ((Cx:real->complex)
                                                 ((real_of_num:num->real)1))
                                                ((APPEND:(complex)list->(complex)list->(complex)list)
                                                 ((REPLICATE:num->complex->(complex)list)
                                                  ((k:num) - 1)
                                                 ((Cx:real->complex)
                                                 ((real_of_num:num->real)0)))
                                                [(a:complex)])))
                                               ==> (?(z:complex).
                                                        (poly:(complex)list->complex->complex)
                                                        (
                                                        (CONS:complex->(complex)list->(complex)list)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                        (
                                                        (APPEND:(complex)list->(complex)list->(complex)list)
                                                        (
                                                        (REPLICATE:num->complex->(complex)list)
                                                        ((k:num) - 1)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)0)))
                                                        [(a:complex)]))
                                                        (z:complex) =
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)0)))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        (
                                                        (CONS:complex->(complex)list->(complex)list)
                                                        (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [170]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),68,62,79,78,77,76,75,89,102,169;
                                              (!(p:(complex)list).
                                                   (LENGTH:(complex)list->num)
                                                   (p:(complex)list) =
                                                   (k:num) + 1 /\
                                                   ~(constant:(complex->complex)->bool)
                                                    ((poly:(complex)list->complex->complex)
                                                    (p:(complex)list))
                                                   ==> (?(z:complex).
                                                        (poly:(complex)list->complex->complex)
                                                        (p:(complex)list)
                                                        (z:complex) =
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)0)))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        (
                                                        (CONS:complex->(complex)list->(complex)list)
                                                        (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [171]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term "CONS (Cx(&1)) (APPEND (REPLICATE (k - 1) (Cx(&0))) [a])")))),68,62,79,78,77,76,75,89,170;
                                              ((k:num) + 1 < (n:num)
                                               ==> (!(p:(complex)list).
                                                        (LENGTH:(complex)list->num)
                                                        (p:(complex)list) =
                                                        (k:num) + 1 /\
                                                        ~
                                                        (constant:(complex->complex)->bool)
                                                        (
                                                        (poly:(complex)list->complex->complex)
                                                        (p:(complex)list))
                                                        ==> 
                                                        (?(z:complex).
                                                        (poly:(complex)list->complex->complex)
                                                        (p:(complex)list)
                                                        (z:complex) =
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)0))))
                                              ==> (?(w:complex).
                                                       (real_lt:real->real->bool)
                                                       ((complex_norm:complex->real)
                                                       ((complex_add:complex->complex->complex)
                                                        (
                                                        (Cx:real->complex)
                                                        (
                                                        (real_of_num:num->real)1))
                                                       ((complex_mul:complex->complex->complex)
                                                        (
                                                        (complex_pow:complex->num->complex)
                                                        (w:complex)
                                                        (k:num))
                                                       ((poly:(complex)list->complex->complex)
                                                        (
                                                        (CONS:complex->(complex)list->(complex)list)
                                                        (a:complex)
                                                        (s:(complex)list))
                                                       (w:complex)))))
                                                       ((real_of_num:num->real)1)) [172]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),68,62,79,78,77,76,75,89,92,171;
                                              ?(w:complex).
                                                  (real_lt:real->real->bool)
                                                  ((complex_norm:complex->real)
                                                  ((complex_add:complex->complex->complex)
                                                   ((Cx:real->complex)
                                                   ((real_of_num:num->real)1))
                                                  ((complex_mul:complex->complex->complex)
                                                   ((complex_pow:complex->num->complex)
                                                    (w:complex)
                                                   (k:num))
                                                  ((poly:(complex)list->complex->complex)
                                                   ((CONS:complex->(complex)list->(complex)list)
                                                    (a:complex)
                                                   (s:(complex)list))
                                                  (w:complex)))))
                                                  ((real_of_num:num->real)1) [173]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "k + 1")))),68,62,57,79,78,77,76,75,89,172;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),68,62,57,79,78,77,76,75,89,173;
                                            ?(w:complex).
                                                (real_lt:real->real->bool)
                                                ((complex_norm:complex->real)
                                                ((complex_add:complex->complex->complex)
                                                 ((Cx:real->complex)
                                                 ((real_of_num:num->real)1))
                                                ((complex_mul:complex->complex->complex)
                                                 ((complex_pow:complex->num->complex)
                                                  (w:complex)
                                                 (k:num))
                                                ((poly:(complex)list->complex->complex)
                                                 ((CONS:complex->(complex)list->(complex)list)
                                                  (a:complex)
                                                 (s:(complex)list))
                                                (w:complex)))))
                                                ((real_of_num:num->real)1) [174]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k + 1 = n")),68,62,57,79,78,77,76,75,80,88;
                                            ?(w:complex).
                                                (real_lt:real->real->bool)
                                                ((complex_norm:complex->real)
                                                ((complex_add:complex->complex->complex)
                                                 ((poly:(complex)list->complex->complex)
                                                  (r:(complex)list)
                                                 ((Cx:real->complex)
                                                 ((real_of_num:num->real)0)))
                                                ((complex_mul:complex->complex->complex)
                                                 ((complex_pow:complex->num->complex)
                                                  (w:complex)
                                                 (k:num))
                                                ((poly:(complex)list->complex->complex)
                                                 ((CONS:complex->(complex)list->(complex)list)
                                                  (a:complex)
                                                 (s:(complex)list))
                                                (w:complex)))))
                                                ((real_of_num:num->real)1) [175]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),68,62,57,79,78,77,76,75,174;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),68,62,57,79,78,77,76,75,175;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) MP_TAC)),68,62,57,58,41,42,71,73,74;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),68,62,57,58,41,42,71,72;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),68,62,57,58,41,42,70;
                                    (?(k:num) (a:complex) 
                                         (q:(complex)list).
                                         ~((a:complex) =
                                           (Cx:real->complex)
                                           ((real_of_num:num->real)0)) /\
                                         ~((k:num) = 0) /\
                                         (LENGTH:(complex)list->num)
                                         (q:(complex)list) +
                                         (k:num) +
                                         1 =
                                         (LENGTH:(complex)list->num)
                                         (r:(complex)list) /\
                                         (!(z:complex).
                                              (poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                              (z:complex) =
                                              (complex_add:complex->complex->complex)
                                              (
                                              (poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                              (
                                              (Cx:real->complex)
                                              (
                                              (real_of_num:num->real)0)))
                                              (
                                              (complex_mul:complex->complex->complex)
                                              (
                                              (complex_pow:complex->num->complex)
                                              (z:complex)
                                              (k:num))
                                              (
                                              (poly:(complex)list->complex->complex)
                                              (
                                              (CONS:complex->(complex)list->(complex)list)
                                              (a:complex)
                                              (q:(complex)list))
                                              (z:complex)))))
                                    ==> (?(w:complex).
                                             (real_lt:real->real->bool)
                                             ((complex_norm:complex->real)
                                             ((poly:(complex)list->complex->complex)
                                              (r:(complex)list)
                                             (w:complex)))
                                             ((real_of_num:num->real)1)) [176]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k:num")
     (X_CHOOSE_THEN (parse_term "a:complex")
        (X_CHOOSE_THEN (parse_term "s:complex list") MP_TAC)))),68,62,57,58,41,42,69;
                                    ?(w:complex).
                                        (real_lt:real->real->bool)
                                        ((complex_norm:complex->real)
                                        ((poly:(complex)list->complex->complex)
                                         (r:(complex)list)
                                        (w:complex)))
                                        ((real_of_num:num->real)1) [177]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP POLY_DECOMPOSE))),68,62,57,58,41,42,176;
                                    ?(w:complex).
                                        (real_lt:real->real->bool)
                                        ((complex_norm:complex->real)
                                        ((complex_mul:complex->complex->complex)
                                         ((poly:(complex)list->complex->complex)
                                          (r:(complex)list)
                                         (w:complex))
                                        (a0:complex)))
                                        ((complex_norm:complex->real)
                                        (a0:complex)) [178] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_LT_RDIV_EQ;
  COMPLEX_NORM_NZ;
  COMPLEX_NORM_MUL;
  REAL_DIV_REFL;
  COMPLEX_NORM_ZERO]),68,62,57,58,41,42,177;
                                    ?(w:complex).
                                        (real_lt:real->real->bool)
                                        ((complex_norm:complex->real)
                                        ((poly:(complex)list->complex->complex)
                                         (q:(complex)list)
                                        (w:complex)))
                                        ((complex_norm:complex->real)
                                        (a0:complex)) [179]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,42,41,58,57,56,55,54,62,68,178;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),32,42,41,58,57,56,55,54,62,68,179;
                                  ?(w:complex).
                                      (real_lt:real->real->bool)
                                      ((complex_norm:complex->real)
                                      ((poly:(complex)list->complex->complex)
                                       (q:(complex)list)
                                      (w:complex)))
                                      ((complex_norm:complex->real)
                                      (a0:complex)) [180]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "poly r (Cx(&0)) = Cx(&1)") ASSUME_TAC),32,42,41,58,57,56,55,54,62,66,67;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),32,42,41,58,57,56,55,54,62,180;
                                ?(w:complex).
                                    (real_lt:real->real->bool)
                                    ((complex_norm:complex->real)
                                    ((poly:(complex)list->complex->complex)
                                     (q:(complex)list)
                                    (w:complex)))
                                    ((complex_norm:complex->real)
                                    (a0:complex)) [181]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(constant(poly r))") ASSUME_TAC),32,42,41,58,57,56,55,54,60,61;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),32,42,41,58,57,56,55,54,181;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "LENGTH(q:complex list) = LENGTH(r:complex list)")
  SUBST_ALL_TAC),32,42,41,40,39,38,50,49,52,53;
                            ?(w:complex).
                                (real_lt:real->real->bool)
                                ((complex_norm:complex->real)
                                ((poly:(complex)list->complex->complex)
                                 (q:(complex)list)
                                (w:complex)))
                                ((complex_norm:complex->real)
                                (a0:complex)) [182]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "(r:(complex)list) =\n(MAP:(complex->complex)->(complex)list->(complex)list)\n((complex_mul:complex->complex->complex)\n((complex_inv:complex->complex) (a0:complex)))\n(q:(complex)list)")),32,42,41,40,39,38,47,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),32,42,41,40,39,38,47,182;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(z:complex).\n    (poly:(complex)list->complex->complex) (q:(complex)list) (z:complex) =\n    (complex_mul:complex->complex->complex)\n    ((poly:(complex)list->complex->complex)\n     ((MAP:(complex->complex)->(complex)list->(complex)list)\n      ((complex_mul:complex->complex->complex)\n      ((complex_inv:complex->complex) (a0:complex)))\n     (q:(complex)list))\n    (z:complex))\n    (a0:complex)")
  ASSUME_TAC),32,42,41,40,39,38,45,46;
                        ?(w:complex).
                            (real_lt:real->real->bool)
                            ((complex_norm:complex->real)
                            ((poly:(complex)list->complex->complex)
                             (q:(complex)list)
                            (w:complex)))
                            ((complex_norm:complex->real)
                            ((poly:(complex)list->complex->complex)
                             (q:(complex)list)
                            ((Cx:real->complex)
                            ((real_of_num:num->real)0)))) [183]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "a0 = poly q (Cx(&0))")),32,34,22,24,4,37;
                        ~(!(w:complex).
                              (real_le:real->real->bool)
                              ((complex_norm:complex->real)
                              ((poly:(complex)list->complex->complex)
                               (q:(complex)list)
                              ((Cx:real->complex)
                              ((real_of_num:num->real)0))))
                              ((complex_norm:complex->real)
                              ((poly:(complex)list->complex->complex)
                               (q:(complex)list)
                              (w:complex)))) [184]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; REAL_NOT_LE]),32,34,22,24,4,183;
                        (!(w:complex).
                             (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (q:(complex)list)
                             ((Cx:real->complex)
                             ((real_of_num:num->real)0))))
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (q:(complex)list)
                             (w:complex))))
                        ==> (?(z:complex).
                                 (poly:(complex)list->complex->complex)
                                 (p:(complex)list)
                                 (z:complex) =
                                 (Cx:real->complex)
                                 ((real_of_num:num->real)0)) [185]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),32,34,22,24,4,184;
                        ?(z:complex).
                            (poly:(complex)list->complex->complex)
                            (p:(complex)list)
                            (z:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0) [186] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!(w:complex).\n    (real_le:real->real->bool)\n    ((complex_norm:complex->real)\n    ((poly:(complex)list->complex->complex) (q:(complex)list)\n    ((Cx:real->complex) ((real_of_num:num->real)0))))\n    ((complex_norm:complex->real)\n    ((poly:(complex)list->complex->complex) (q:(complex)list) (w:complex)))")
  MP_TAC),4,24,23,22,35,34,33,32,36,185;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,24,23,22,35,34,33,32,186;
                      ?(z:complex).
                          (poly:(complex)list->complex->complex)
                          (p:(complex)list)
                          (z:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0) [187]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "poly p c = poly q (Cx(&0))") SUBST_ALL_TAC),4,24,23,22,21,20,19,29,30,31;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,24,23,22,21,20,19,29,187;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~constant(poly q)") ASSUME_TAC),4,24,23,22,21,20,19,27,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) ASSUME_TAC)),4,8,7,10,12,16,18;
                (?(q:(complex)list).
                     (LENGTH:(complex)list->num) (q:(complex)list) =
                     (LENGTH:(complex)list->num) (p:(complex)list) /\
                     (!(x:complex).
                          (poly:(complex)list->complex->complex)
                          (q:(complex)list)
                          (x:complex) =
                          (poly:(complex)list->complex->complex)
                          (p:(complex)list)
                          (
                          (complex_add:complex->complex->complex)
                          (c:complex)
                          (x:complex))))
                ==> (?(z:complex).
                         (poly:(complex)list->complex->complex)
                         (p:(complex)list)
                         (z:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0)) [188]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:complex list") MP_TAC)),4,8,7,10,12,16,17;
                ?(z:complex).
                    (poly:(complex)list->complex->complex)
                    (p:(complex)list)
                    (z:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0) [189]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "c:complex"; parse_term "p:complex list"] POLY_OFFSET)),4,8,7,10,12,16,188;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,8,7,10,12,16,189;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "poly p c = Cx(&0)")),4,8,7,10,12,13,15;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_CHOOSE_TAC (parse_term "c:complex")
  (SPEC (parse_term "p:complex list") POLY_MINIMUM_MODULUS)),4,8,7,10,11;
          2 <= (LENGTH:(complex)list->num) (p:(complex)list)
          ==> (?(z:complex).
                   (poly:(complex)list->complex->complex)
                   (p:(complex)list)
                   (z:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) [190]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP NONCONSTANT_LENGTH))),4,8,7,190;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:complex list")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(n:num) (p:(complex)list).
      (LENGTH:(complex)list->num) (p:(complex)list) = (n:num) /\
      ~(constant:(complex->complex)->bool)
       ((poly:(complex)list->complex->complex) (p:(complex)list))
      ==> (?(z:complex).
            (poly:(complex)list->complex->complex) (p:(complex)list)
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) [191]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!n p. (LENGTH p = n) /\\ ~constant(poly p) ==> ?z. poly p z = Cx(&0)")
  (fun th -> MESON_TAC [th])),191;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alternative version with a syntactic notion of constant polynomial.       *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT = Miz3_inline.prove
 (`!p. ~(?a l. ~(a = Cx(&0)) /\ ALL (\b. b = Cx(&0)) l /\ (p = CONS a l))
       ==> ?z. poly p z = Cx(&0)`,
  ("@binding:Complex/fundamental.ml:644:4:FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT:0", {miz|!(p:(complex)list).
    ~(?(a:complex) (l:(complex)list).
          ~((a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (l:(complex)list) /\
          (p:(complex)list) =
          (CONS:complex->(complex)list->(complex)list) (a:complex)
          (l:(complex)list))
    ==> (?(z:complex).
             (poly:(complex)list->complex->complex) (p:(complex)list)
             (z:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [1]
proof
  ~(?(a:complex) (l:(complex)list).
        ~((a:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
        (ALL:(complex->bool)->(complex)list->bool)
        (\(b:complex).
             (b:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        (l:(complex)list) /\
        [] =
        (CONS:complex->(complex)list->(complex)list) (a:complex)
        (l:(complex)list))
  ==> (?(z:complex).
           (poly:(complex)list->complex->complex) [] (z:complex) =
           (Cx:real->complex) ((real_of_num:num->real)0)) [2]
    by REWRITE_TAC [poly; CONS_11];
  !(h:complex) (t:(complex)list).
      (~(?(a:complex) (l:(complex)list).
             ~((a:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) /\
             (ALL:(complex->bool)->(complex)list->bool)
             (\(b:complex).
                  (b:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0))
             (l:(complex)list) /\
             (t:(complex)list) =
             (CONS:complex->(complex)list->(complex)list) (a:complex)
             (l:(complex)list))
       ==> (?(z:complex).
                (poly:(complex)list->complex->complex)
                (t:(complex)list)
                (z:complex) =
                (Cx:real->complex) ((real_of_num:num->real)0)))
      ==> ~(?(a:complex) (l:(complex)list).
                ~((a:complex) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) /\
                (ALL:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     (b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                (l:(complex)list) /\
                (CONS:complex->(complex)list->(complex)list)
                (h:complex)
                (t:(complex)list) =
                (CONS:complex->(complex)list->(complex)list)
                (a:complex)
                (l:(complex)list))
      ==> (?(z:complex).
               (poly:(complex)list->complex->complex)
               ((CONS:complex->(complex)list->(complex)list)
                (h:complex)
               (t:(complex)list))
               (z:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [3]
  proof
    let h be complex;
    let t be (complex)list;
    assume ~(?(a:complex) (l:(complex)list).
                 ~((a:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0)) /\
                 (ALL:(complex->bool)->(complex)list->bool)
                 (\(b:complex).
                      (b:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
                 (l:(complex)list) /\
                 (t:(complex)list) =
                 (CONS:complex->(complex)list->(complex)list)
                 (a:complex)
                 (l:(complex)list))
           ==> (?(z:complex).
                    (poly:(complex)list->complex->complex)
                    (t:(complex)list)
                    (z:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0)) [4];
    (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
    ==> ~(~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list))
    ==> (?(z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [5]
    proof
      assume (h:complex) =
             (Cx:real->complex) ((real_of_num:num->real)0) [6];
      (complex_mul:complex->complex->complex)
      ((Cx:real->complex) ((real_of_num:num->real)0))
      ((poly:(complex)list->complex->complex) (t:(complex)list)
      ((Cx:real->complex) ((real_of_num:num->real)0))) =
      (Cx:real->complex) ((real_of_num:num->real)0) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO]),6;
      ?(z:complex).
          (complex_mul:complex->complex->complex) (z:complex)
          ((poly:(complex)list->complex->complex) (t:(complex)list)
          (z:complex)) =
          (Cx:real->complex) ((real_of_num:num->real)0) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Cx(&0)")),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_ADD_LID]),6,8;
    ~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
    ==> ~(~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (t:(complex)list))
    ==> (?(z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [9]
    proof
      assume ~((h:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [10];
      ~(ALL:(complex->bool)->(complex)list->bool)
       (\(b:complex).
            (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
       (t:(complex)list)
      ==> (?(z:complex).
               (complex_add:complex->complex->complex) (h:complex)
               ((complex_mul:complex->complex->complex) (z:complex)
               ((poly:(complex)list->complex->complex)
                (t:(complex)list)
               (z:complex))) =
               (Cx:real->complex) ((real_of_num:num->real)0)) [11]
      proof
        assume ~(ALL:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     (b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                (t:(complex)list) [12];
        (!(w:complex).
             ~((w:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
             ==> (poly:(complex)list->complex->complex) [] (w:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            [] [13] from REWRITE_TAC [ALL];
        !(h:complex) (t:(complex)list).
            ((!(w:complex).
                  ~((w:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0))
                  ==> (poly:(complex)list->complex->complex)
                      (t:(complex)list)
                      (w:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
             ==> (ALL:(complex->bool)->(complex)list->bool)
                 (\(b:complex).
                      (b:complex) =
                      (Cx:real->complex) ((real_of_num:num->real)0))
                 (t:(complex)list))
            ==> (!(w:complex).
                     ~((w:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))
                     ==> (poly:(complex)list->complex->complex)
                         ((CONS:complex->(complex)list->(complex)list)
                          (h:complex)
                         (t:(complex)list))
                         (w:complex) =
                         (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (ALL:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     (b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                ((CONS:complex->(complex)list->(complex)list)
                 (h:complex)
                (t:(complex)list)) [14]
        proof
          let h be complex;
          let t be (complex)list;
          assume (!(w:complex).
                      ~((w:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0))
                      ==> (poly:(complex)list->complex->complex)
                          (t:(complex)list)
                          (w:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))
                 ==> (ALL:(complex->bool)->(complex)list->bool)
                     (\(b:complex).
                          (b:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))
                     (t:(complex)list) [15];
          (h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)
          ==> (!(w:complex).
                   ~((w:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                   ==> (poly:(complex)list->complex->complex)
                       ((CONS:complex->(complex)list->(complex)list)
                        (h:complex)
                       (t:(complex)list))
                       (w:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (h:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) /\
              (ALL:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   (b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              (t:(complex)list) [16]
          proof
            assume (h:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0) [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [poly; COMPLEX_ADD_LID; COMPLEX_ENTIRE]),15,17;
          ~((h:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (!(w:complex).
                   ~((w:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                   ==> (poly:(complex)list->complex->complex)
                       ((CONS:complex->(complex)list->(complex)list)
                        (h:complex)
                       (t:(complex)list))
                       (w:complex) =
                       (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (h:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) /\
              (ALL:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   (b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              (t:(complex)list) [18]
          proof
            assume ~((h:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0)) [19];
            !(m:real).
                (!(z:complex).
                     (real_le:real->real->bool)
                     ((complex_norm:complex->real) (z:complex))
                     ((real_of_num:num->real)1)
                     ==> (real_le:real->real->bool)
                         ((complex_norm:complex->real)
                         ((poly:(complex)list->complex->complex)
                          (t:(complex)list)
                         (z:complex)))
                         (m:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (m:real)
                ==> ~(!(w:complex).
                          ~((w:complex) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0))
                          ==> (complex_add:complex->complex->complex)
                              (h:complex)
                              ((complex_mul:complex->complex->complex)
                               (w:complex)
                              ((poly:(complex)list->complex->complex)
                               (t:(complex)list)
                              (w:complex))) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0)) [20]
            proof
              let m be real;
              assume !(z:complex).
                         (real_le:real->real->bool)
                         ((complex_norm:complex->real) (z:complex))
                         ((real_of_num:num->real)1)
                         ==> (real_le:real->real->bool)
                             ((complex_norm:complex->real)
                             ((poly:(complex)list->complex->complex)
                              (t:(complex)list)
                             (z:complex)))
                             (m:real) [21];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (m:real) [22];
              !(x:real).
                  (real_lt:real->real->bool) (x:real)
                  ((real_of_num:num->real)1)
                  ==> (real_lt:real->real->bool) (x:real)
                      ((real_div:real->real->real)
                       ((complex_norm:complex->real) (h:complex))
                      (m:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real)
                  ==> ~(!(w:complex).
                            ~((w:complex) =
                              (Cx:real->complex)
                              ((real_of_num:num->real)0))
                            ==> (complex_add:complex->complex->complex)
                                (h:complex)
                                ((complex_mul:complex->complex->complex)
                                 (w:complex)
                                ((poly:(complex)list->complex->complex)
                                 (t:(complex)list)
                                (w:complex))) =
                                (Cx:real->complex)
                                ((real_of_num:num->real)0)) [23]
              proof
                let x be real;
                assume (real_lt:real->real->bool) (x:real)
                       ((real_of_num:num->real)1) [24];
                assume (real_lt:real->real->bool) (x:real)
                       ((real_div:real->real->real)
                        ((complex_norm:complex->real) (h:complex))
                       (m:real)) [25];
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (x:real) [26];
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                (m:real)) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [REAL_LE_LMUL;
  REAL_ABS_POS;
  COMPLEX_NORM_CX;
  REAL_ARITH (parse_term "&0 < x /\\ x < &1 ==> abs(x) <= &1")]),15,19,22,21,26,25,24;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                (m:real)) /\
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                (m:real))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 (m:real))
                (m:real)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LT_RMUL; REAL_ARITH (parse_term "&0 < x /\\ x < a ==> abs(x) < a")]),15,19,22,21,26,25,24,27;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_abs:real->real) (x:real))
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    ((Cx:real->complex) (x:real)))))
                    (y:real) /\
                    (real_lt:real->real->bool) (y:real)
                    ((real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((complex_norm:complex->real) (h:complex))
                     (m:real))
                    (m:real)) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x) * m")),15,19,22,21,26,25,24,28;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 (m:real))
                (m:real)) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),15,19,22,21,26,25,24,29;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 (m:real))
                (m:real))
                ((complex_norm:complex->real) (h:complex)) [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_REFL; REAL_DIV_RMUL; REAL_LT_IMP_NZ]),15,19,22,21,26,25,24;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 (m:real))
                (m:real)) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((complex_norm:complex->real) (h:complex))
                 (m:real))
                (m:real))
                ((complex_norm:complex->real) (h:complex)) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,19,22,21,26,25,24,30,31;
                ?(y:real).
                    (real_lt:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_abs:real->real) (x:real))
                    ((complex_norm:complex->real)
                    ((poly:(complex)list->complex->complex)
                     (t:(complex)list)
                    ((Cx:real->complex) (x:real)))))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((complex_norm:complex->real) (h:complex)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(real_mul:real->real->real)\n((real_div:real->real->real) ((complex_norm:complex->real) (h:complex))\n(m:real))\n(m:real)")),15,19,22,21,26,25,24,32;
                (real_lt:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real) (x:real))
                ((complex_norm:complex->real)
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((complex_norm:complex->real) (h:complex)) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),15,19,22,21,26,25,24,33;
                (real_lt:real->real->bool)
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex)
                 ((Cx:real->complex) (x:real))
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))))
                ((complex_norm:complex->real) (h:complex)) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_CX]),15,19,22,21,26,25,24,34;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((complex_norm:complex->real)
                ((complex_mul:complex->complex->complex)
                 ((Cx:real->complex) (x:real))
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real))))))
                ((real_abs:real->real)
                ((complex_norm:complex->real) (h:complex))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_abs; COMPLEX_NORM_POS]),15,19,22,21,26,25,24,35;
                ~((complex_norm:complex->real)
                  ((complex_mul:complex->complex->complex)
                   ((Cx:real->complex) (x:real))
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  ((Cx:real->complex) (x:real)))) =
                  (complex_norm:complex->real) (h:complex)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "abs(a) < abs(b) ==> ~(a = b)"))),15,19,22,21,26,25,24,36;
                (complex_norm:complex->real)
                ((complex_mul:complex->complex->complex)
                 ((Cx:real->complex) (x:real))
                ((poly:(complex)list->complex->complex)
                 (t:(complex)list)
                ((Cx:real->complex) (x:real)))) =
                (complex_norm:complex->real)
                ((complex_neg:complex->complex) (h:complex))
                ==> (F:bool) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_NEG]),15,19,22,21,26,25,24,37;
                ~((complex_mul:complex->complex->complex)
                  ((Cx:real->complex) (x:real))
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  ((Cx:real->complex) (x:real))) =
                  (complex_neg:complex->complex) (h:complex)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(complex_norm:complex->real)")))),15,19,22,21,26,25,24,38;
                ~((complex_add:complex->complex->complex) (h:complex)
                  ((complex_mul:complex->complex->complex)
                   ((Cx:real->complex) (x:real))
                  ((poly:(complex)list->complex->complex)
                   (t:(complex)list)
                  ((Cx:real->complex) (x:real)))) =
                  (Cx:real->complex) ((real_of_num:num->real)0)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SIMPLE_COMPLEX_ARITH
     (parse_term
        "((complex_add:complex->complex->complex) (x:complex) (y:complex) =\n (Cx:real->complex) ((real_of_num:num->real)0)) =\n(y:complex) =\n(complex_neg:complex->complex) (x:complex)")]),15,19,22,21,26,25,24,39;
                (~((Cx:real->complex) (x:real) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
                 ==> (complex_add:complex->complex->complex)
                     (h:complex)
                     ((complex_mul:complex->complex->complex)
                      ((Cx:real->complex) (x:real))
                     ((poly:(complex)list->complex->complex)
                      (t:(complex)list)
                     ((Cx:real->complex) (x:real)))) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                ==> (F:bool) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CX_INJ; REAL_LT_IMP_NZ]),15,19,22,21,26,25,24,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Cx(x)")))),15,19,22,21,26,25,24,41;
              (?(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) /\
                   (real_lt:real->real->bool) (e:real)
                   ((real_div:real->real->real)
                    ((complex_norm:complex->real) (h:complex))
                   (m:real)) /\
                   (real_lt:real->real->bool) (e:real)
                   ((real_of_num:num->real)1))
              ==> ~(!(w:complex).
                        ~((w:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))
                        ==> (complex_add:complex->complex->complex)
                            (h:complex)
                            ((complex_mul:complex->complex->complex)
                             (w:complex)
                            ((poly:(complex)list->complex->complex)
                             (t:(complex)list)
                            (w:complex))) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0)) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:real") STRIP_ASSUME_TAC)),15,19,22,21,23;
              ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_div:real->real->real)
                ((complex_norm:complex->real) (h:complex))
               (m:real)) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_of_num:num->real)1)
               ==> (?(e:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (e:real) /\
                        (real_lt:real->real->bool) (e:real)
                        ((real_div:real->real->real)
                         ((complex_norm:complex->real) (h:complex))
                        (m:real)) /\
                        (real_lt:real->real->bool) (e:real)
                        ((real_of_num:num->real)1)))
              ==> ~(!(w:complex).
                        ~((w:complex) =
                          (Cx:real->complex) ((real_of_num:num->real)0))
                        ==> (complex_add:complex->complex->complex)
                            (h:complex)
                            ((complex_mul:complex->complex->complex)
                             (w:complex)
                            ((poly:(complex)list->complex->complex)
                             (t:(complex)list)
                            (w:complex))) =
                            (Cx:real->complex)
                            ((real_of_num:num->real)0)) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_01; REAL_LT_DIV; COMPLEX_NORM_NZ]),15,19,22,21,42;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term
        "(real_div:real->real->real) ((complex_norm:complex->real) (h:complex))\n(m:real)";
     parse_term "&1"] REAL_DOWN2)),15,19,22,21,43;
            (?(m:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (m:real) /\
                 (!(z:complex).
                      (real_le:real->real->bool)
                      ((complex_norm:complex->real) (z:complex))
                      ((real_of_num:num->real)1)
                      ==> (real_le:real->real->bool)
                          ((complex_norm:complex->real)
                          ((poly:(complex)list->complex->complex)
                           (t:(complex)list)
                          (z:complex)))
                          (m:real)))
            ==> ~(!(w:complex).
                      ~((w:complex) =
                        (Cx:real->complex) ((real_of_num:num->real)0))
                      ==> (complex_add:complex->complex->complex)
                          (h:complex)
                          ((complex_mul:complex->complex->complex)
                           (w:complex)
                          ((poly:(complex)list->complex->complex)
                           (t:(complex)list)
                          (w:complex))) =
                          (Cx:real->complex) ((real_of_num:num->real)0)) [44]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:real") STRIP_ASSUME_TAC)),15,19,20;
            ~(!(w:complex).
                  ~((w:complex) =
                    (Cx:real->complex) ((real_of_num:num->real)0))
                  ==> (complex_add:complex->complex->complex)
                      (h:complex)
                      ((complex_mul:complex->complex->complex)
                       (w:complex)
                      ((poly:(complex)list->complex->complex)
                       (t:(complex)list)
                      (w:complex))) =
                      (Cx:real->complex) ((real_of_num:num->real)0)) [45]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "t:complex list"; parse_term "&1"] POLY_BOUND_EXISTS)),15,19,44;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [poly; COMPLEX_ADD_LID; COMPLEX_ENTIRE]),15,19,45;
          (!(w:complex).
               ~((w:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
               ==> (poly:(complex)list->complex->complex)
                   ((CONS:complex->(complex)list->(complex)list)
                    (h:complex)
                   (t:(complex)list))
                   (w:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
          ==> (h:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0) /\
              (ALL:(complex->bool)->(complex)list->bool)
              (\(b:complex).
                   (b:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
              (t:(complex)list) [46]
            by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "h = Cx(&0)")),15,16,18;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL]),15,46;
        !(p:(complex)list).
            (!(w:complex).
                 ~((w:complex) =
                   (Cx:real->complex) ((real_of_num:num->real)0))
                 ==> (poly:(complex)list->complex->complex)
                     (p:(complex)list)
                     (w:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
            ==> (ALL:(complex->bool)->(complex)list->bool)
                (\(b:complex).
                     (b:complex) =
                     (Cx:real->complex) ((real_of_num:num->real)0))
                (p:(complex)list) [47]
          by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),13,14;
        (!(w:complex).
             ~((w:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
             ==> (poly:(complex)list->complex->complex)
                 (t:(complex)list)
                 (w:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list) [48]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:complex list"), (parse_term "p:complex list"))),47;
        (!(w:complex).
             (complex_mul:complex->complex->complex) (w:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (w:complex)) =
             (Cx:real->complex) ((real_of_num:num->real)0))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list) [49]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_ENTIRE; TAUT (parse_term "a \\/ b <=> ~a ==> b")]),48;
        (!(w:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (w:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (w:complex))) =
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex)
              ((Cx:real->complex) ((real_of_num:num->real)0))
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             ((Cx:real->complex) ((real_of_num:num->real)0)))))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list) [50]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_EQ_ADD_LCANCEL]),49;
        (!(w:complex) (z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (w:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (w:complex))) =
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list) [51] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "Cx(&0)")))
     (ONCE_REWRITE_RULE [SWAP_FORALL_THM]))),50;
        (constant:(complex->complex)->bool)
        ((poly:(complex)list->complex->complex)
        ((CONS:complex->(complex)list->(complex)list) (h:complex)
        (t:(complex)list)))
        ==> (ALL:(complex->bool)->(complex)list->bool)
            (\(b:complex).
                 (b:complex) =
                 (Cx:real->complex) ((real_of_num:num->real)0))
            (t:(complex)list) [52]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [constant; poly; REAL_EQ_LADD]),51;
        ~(ALL:(complex->bool)->(complex)list->bool)
         (\(b:complex).
              (b:complex) =
              (Cx:real->complex) ((real_of_num:num->real)0))
         (t:(complex)list)
        ==> ~(constant:(complex->complex)->bool)
             ((poly:(complex)list->complex->complex)
             ((CONS:complex->(complex)list->(complex)list) (h:complex)
             (t:(complex)list))) [53]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "~b ==> ~a <=> a ==> b")]),10,52;
        ~(constant:(complex->complex)->bool)
         ((poly:(complex)list->complex->complex)
         ((CONS:complex->(complex)list->(complex)list) (h:complex)
         (t:(complex)list))) [54]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~ALL (\\b. b = Cx (&0)) t")),10,12,53;
        ?(z:complex).
            (poly:(complex)list->complex->complex)
            ((CONS:complex->(complex)list->(complex)list) (h:complex)
            (t:(complex)list))
            (z:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0) [55]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_ALGEBRA),10,12,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 poly)]),10,12,55;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COMPLEX_ADD_LID]),10,11;
    ~(~((h:complex) = (Cx:real->complex) ((real_of_num:num->real)0)) /\
      (ALL:(complex->bool)->(complex)list->bool)
      (\(b:complex).
           (b:complex) = (Cx:real->complex) ((real_of_num:num->real)0))
      (t:(complex)list))
    ==> (?(z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [56]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "h = Cx(&0)")),5,9;
    ~(?(a:complex) (l:(complex)list).
          (h:complex) = (a:complex) /\
          (t:(complex)list) = (l:(complex)list) /\
          ~((a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (l:(complex)list))
    ==> (?(z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [57]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),56;
    ~(?(a:complex) (l:(complex)list).
          ~((a:complex) =
            (Cx:real->complex) ((real_of_num:num->real)0)) /\
          (ALL:(complex->bool)->(complex)list->bool)
          (\(b:complex).
               (b:complex) =
               (Cx:real->complex) ((real_of_num:num->real)0))
          (l:(complex)list) /\
          (h:complex) = (a:complex) /\
          (t:(complex)list) = (l:(complex)list))
    ==> (?(z:complex).
             (complex_add:complex->complex->complex) (h:complex)
             ((complex_mul:complex->complex->complex) (z:complex)
             ((poly:(complex)list->complex->complex) (t:(complex)list)
             (z:complex))) =
             (Cx:real->complex) ((real_of_num:num->real)0)) [58]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [AC CONJ_ACI (parse_term "a /\\ b /\\ c /\\ d <=> c /\\ d /\\ a /\\ b")]),57;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly; CONS_11]),4,58;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

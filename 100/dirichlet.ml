(* ========================================================================= *)
(* Dirichlet's theorem.                                                      *)
(* ========================================================================= *)

needs "Library/products.ml";;
needs "Library/agm.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;

prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Rearranging a certain kind of double sum.                                 *)
(* ------------------------------------------------------------------------- *)

let VSUM_VSUM_DIVISORS = Miz3_inline.prove
 (`!f x. vsum (1..x) (\n. vsum {d | d divides n} (f n)) =
         vsum (1..x) (\n. vsum (1..(x DIV n)) (\k. f (k * n) n))`,
  ("@binding:100/dirichlet.ml:19:4:VSUM_VSUM_DIVISORS:0", {miz|!(f:num->num->real^?1746637) x. (vsum (1..x) (\n. vsum {d | d divides n} (f n)) =
vsum (1..x) (\n. vsum (1..x DIV n) (\k. f (k * n) n))) by (SIMP_TAC [VSUM; FINITE_DIVISORS; LE_1] THEN SIMP_TAC [VSUM; FINITE_NUMSEG; ITERATE_ITERATE_DIVISORS; MONOIDAL_VECTOR_ADD]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful approximation lemmas.                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_EXP_1_LE_4 = Miz3_inline.prove
 (`exp(&1) <= &4`,
  ("@binding:100/dirichlet.ml:30:4:REAL_EXP_1_LE_4:0", {miz|exp (&1) <= &4
proof
  exp (&1 / &2) <= &2 [sufficient4] by (MP_TAC (SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN REAL_ARITH_TAC);
  &0 <= exp (&1 / &2) /\
  exp (&1 / &2) <= &2 /\
  &0 <= exp (&1 / &2) /\
  exp (&1 / &2) <= &2 [sufficient3] by REWRITE_TAC [REAL_EXP_POS_LE], sufficient4;
  exp (&1 / &2) * exp (&1 / &2) <= &2 * &2 [sufficient2] by MATCH_MP_TAC REAL_LE_MUL2, sufficient3;
  exp (&1 / &2 + &1 / &2) <= &4 [sufficient] by REWRITE_TAC [REAL_ARITH `&4 = &2 * &2`; REAL_EXP_ADD], sufficient2;
qed by ONCE_REWRITE_TAC
  [ARITH_RULE `&1 = &1 / &2 + &1 / &2`; REAL_EXP_ADD], sufficient;
|miz}));;

let DECREASING_LOG_OVER_N = Miz3_inline.prove
 (`!n. 4 <= n ==> log(&n + &1) / (&n + &1) <= log(&n) / &n`,
  ("@binding:100/dirichlet.ml:37:4:DECREASING_LOG_OVER_N:0", {miz|!n.
    4 <= n
    ==> real_le
        (real_div (log (real_add (real_of_num n) (real_of_num 1)))
        (real_add (real_of_num n) (real_of_num 1)))
        (real_div (log (real_of_num n)) (real_of_num n)) [1]
proof
  !n.
      real_le (real_of_num 4) (real_of_num n)
      ==> real_le
          (real_div (log (real_add (real_of_num n) (real_of_num 1)))
          (real_add (real_of_num n) (real_of_num 1)))
          (real_div (log (real_of_num n)) (real_of_num n)) [2]
  proof
    let n be num;
    assume real_le (real_of_num 4) (real_of_num n) [3];
    !w.
    Im w = (real_of_num 0) /\
    real_le (real_of_num n) (Re w) /\
    real_le (Re w) (real_add (real_of_num n) (real_of_num 1))
    ==> ((\z. complex_div (clog z) z) has_complex_derivative
    complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
    (complex_pow w 2))
    (at w) [4]
    proof
      let w be real^2;
      real_le (Re w) (real_add (real_of_num n) (real_of_num 1))
      ==> real_le (real_of_num n) (Re w)
      ==> Im w = (real_of_num 0)
      ==> ((\z. complex_div (clog z) z) has_complex_derivative
           complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
           (complex_pow w 2))
          (at w) [5]
      proof
        assume real_le (Re w)
               (real_add (real_of_num n) (real_of_num 1)) [6];
        assume real_le (real_of_num n) (Re w) [7];
        assume Im w = (real_of_num 0) [8];
        real_lt (real_of_num 0) (Re w) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,8,7,6;
        w = Cx (real_of_num 0)
        ==> real_lt (real_of_num 0) (Re w)
        ==> ((Im w = (real_of_num 0)
              ==> real_lt (real_of_num 0) (Re w)) /\
             ~(w = Cx (real_of_num 0))) /\
            complex_div
            (vector_sub
             (complex_mul
              (complex_mul (Cx (real_of_num 1)) (complex_inv w))
             w)
            (complex_mul (clog w) (Cx (real_of_num 1))))
            (complex_pow w 2) =
            complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
            (complex_pow w 2) [10]
        proof
          assume w = Cx (real_of_num 0) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [RE_CX; REAL_LT_REFL]),3,8,7,6,11;
        ~(w = Cx (real_of_num 0))
        ==> real_lt (real_of_num 0) (Re w)
        ==> ((Im w = (real_of_num 0)
              ==> real_lt (real_of_num 0) (Re w)) /\
             ~(w = Cx (real_of_num 0))) /\
            complex_div
            (vector_sub
             (complex_mul
              (complex_mul (Cx (real_of_num 1)) (complex_inv w))
             w)
            (complex_mul (clog w) (Cx (real_of_num 1))))
            (complex_pow w 2) =
            complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
            (complex_pow w 2) [12]
        proof
          assume ~(w = Cx (real_of_num 0)) [13];
          real_lt (real_of_num 0) (Re w)
          ==> complex_div
              (vector_sub
               (complex_mul
                (complex_mul (Cx (real_of_num 1)) (complex_inv w))
               w)
              (complex_mul (clog w) (Cx (real_of_num 1))))
              (complex_pow w 2) =
              complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
              (complex_pow w 2) [14]
          proof
            assume real_lt (real_of_num 0) (Re w) [15];
            ~(w = Cx (real_of_num 0))
            ==> complex_div
                (vector_sub
                 (complex_mul
                  (complex_mul (Cx (real_of_num 1)) (complex_inv w))
                 w)
                (complex_mul (clog w) (Cx (real_of_num 1))))
                (complex_pow w 2) =
                complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
                (complex_pow w 2) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),3,8,7,6,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(w = Cx(&0))")),3,8,7,6,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RE_CX; REAL_LT_REFL]),3,8,7,6,13,14;
        real_lt (real_of_num 0) (Re w)
        ==> ((Im w = (real_of_num 0)
              ==> real_lt (real_of_num 0) (Re w)) /\
             ~(w = Cx (real_of_num 0))) /\
            complex_div
            (vector_sub
             (complex_mul
              (complex_mul (Cx (real_of_num 1)) (complex_inv w))
             w)
            (complex_mul (clog w) (Cx (real_of_num 1))))
            (complex_pow w 2) =
            complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
            (complex_pow w 2) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w = Cx(&0)")),3,8,7,6,10,12;
        ((Im w = (real_of_num 0) ==> real_lt (real_of_num 0) (Re w)) /\
         ~(w = Cx (real_of_num 0))) /\
        complex_div
        (vector_sub
         (complex_mul
          (complex_mul (Cx (real_of_num 1)) (complex_inv w))
         w)
        (complex_mul (clog w) (Cx (real_of_num 1))))
        (complex_pow w 2) =
        complex_div (vector_sub (Cx (real_of_num 1)) (clog w))
        (complex_pow w 2) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < Re w") MP_TAC),3,8,7,6,9,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),3,8,7,6,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,5;
    !u.
    Im u = (real_of_num 0) /\
    real_le (real_of_num n) (Re u) /\
    real_le (Re u) (real_add (real_of_num n) (real_of_num 1))
    ==> ((\z. complex_div (clog z) z) has_complex_derivative
    complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
    (complex_pow u 2))
    (at u) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "w:complex")),3,4;
    !z.
    real_le (Re z) (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (real_of_num n) (Re z)
    ==> Im z = (real_of_num 0)
    ==> real_sub
    (Re
    (complex_div (clog (Cx (real_add (real_of_num n) (real_of_num 1))))
    (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Re (complex_div (clog (Cx (real_of_num n))) (Cx (real_of_num n)))) =
    Re
    (complex_mul
    (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
    (complex_pow z 2))
    (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (real_of_num n))))
    ==> real_le
    (real_div (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_div (log (real_of_num n)) (real_of_num n)) [20]
    proof
      let z be real^2;
      assume real_le (Re z) (real_add (real_of_num n) (real_of_num 1)) [21];
      assume real_le (real_of_num n) (Re z) [22];
      assume Im z = (real_of_num 0) [23];
      real_lt (real_of_num 0) (real_of_num n) /\
      real_lt (real_of_num 0)
      (real_add (real_of_num n) (real_of_num 1)) [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,23,22,21;
      real_lt (real_of_num 0)
      (real_add (real_of_num n) (real_of_num 1))
      ==> real_lt (real_of_num 0) (real_of_num n)
      ==> real_sub
          (Re
          (complex_div
           (clog (Cx (real_add (real_of_num n) (real_of_num 1))))
          (Cx (real_add (real_of_num n) (real_of_num 1)))))
          (Re
          (complex_div (clog (Cx (real_of_num n)))
          (Cx (real_of_num n)))) =
          Re
          (complex_mul
           (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
           (complex_pow z 2))
          (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
          (Cx (real_of_num n))))
      ==> real_le
          (real_div (log (real_add (real_of_num n) (real_of_num 1)))
          (real_add (real_of_num n) (real_of_num 1)))
          (real_div (log (real_of_num n)) (real_of_num n)) [25]
      proof
        assume real_lt (real_of_num 0)
               (real_add (real_of_num n) (real_of_num 1)) [26];
        assume real_lt (real_of_num 0) (real_of_num n) [27];
        ?u. z = Cx u [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL; real]),3,23,22,21,27,26;
        !u.
            real_lt (real_of_num 0)
            (real_add (real_of_num n) (real_of_num 1))
            ==> real_lt (real_of_num 0) (real_of_num n)
            ==> real_le (Re (Cx u))
                (real_add (real_of_num n) (real_of_num 1))
            ==> real_le (real_of_num n) (Re (Cx u))
            ==> Im (Cx u) = (real_of_num 0)
            ==> real_le (real_of_num 0)
                (real_neg
                (Re
                (complex_div
                 (vector_sub (Cx (real_of_num 1)) (clog (Cx u)))
                (complex_pow (Cx u) 2)))) [29]
        proof
          let u be real;
          assume real_lt (real_of_num 0)
                 (real_add (real_of_num n) (real_of_num 1)) [30];
          assume real_lt (real_of_num 0) (real_of_num n) [31];
          assume real_le (Re (Cx u))
                 (real_add (real_of_num n) (real_of_num 1)) [32];
          assume real_le (real_of_num n) (Re (Cx u)) [33];
          assume Im (Cx u) = (real_of_num 0) [34];
          real_lt (real_of_num 0)
          (real_add (real_of_num n) (real_of_num 1))
          ==> real_lt (real_of_num 0) (real_of_num n)
          ==> real_le u (real_add (real_of_num n) (real_of_num 1))
          ==> real_le (real_of_num n) u
          ==> T
          ==> real_le (real_of_num 0)
              (real_neg
              (Re
              (complex_div
               (vector_sub (Cx (real_of_num 1)) (clog (Cx u)))
              (complex_pow (Cx u) 2)))) [35]
          proof
            assume real_lt (real_of_num 0)
                   (real_add (real_of_num n) (real_of_num 1)) [36];
            assume real_lt (real_of_num 0) (real_of_num n) [37];
            assume real_le u (real_add (real_of_num n) (real_of_num 1)) [38];
            assume real_le (real_of_num n) u [39];
            assume T [40];
            real_lt (real_of_num 0) u [41]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,39,38,37,36;
            real_lt (real_of_num 0) u
            ==> real_le (real_of_num 0)
                (real_neg
                (Re
                (complex_div
                 (vector_sub (Cx (real_of_num 1)) (clog (Cx u)))
                (complex_pow (Cx u) 2)))) [42]
            proof
              assume real_lt (real_of_num 0) u [43];
              real_le (exp (real_of_num 1)) (real_of_num 4)
              ==> real_le (exp (real_of_num 1)) u [44]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,39,38,37,36,43;
              real_le (exp (real_of_num 1)) u [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC REAL_EXP_1_LE_4),3,39,38,37,36,43,44;
              real_lt (real_of_num 0) (exp (real_of_num 1)) /\
              real_le (exp (real_of_num 1)) u [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EXP_POS_LT]),3,39,38,37,36,43,45;
              real_le (log (exp (real_of_num 1))) (log u) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LOG_MONO_LE_IMP),3,39,38,37,36,43,46;
              real_le (real_of_num 1) (log u) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP]),3,39,38,37,36,43,47;
              real_le (real_of_num 0)
              (real_sub (log u) (real_of_num 1)) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LE]),3,39,38,37,36,43,48;
              real_le (real_of_num 0)
              (real_sub (log u) (real_of_num 1)) /\
              real_le (real_of_num 0) (real_pow (real_inv u) 2) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE]),3,39,38,37,36,43,49;
              real_le (real_of_num 0)
              (real_mul (real_sub (log u) (real_of_num 1))
              (real_pow (real_inv u) 2)) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),3,39,38,37,36,43,50;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM CX_LOG;
  GSYM CX_SUB;
  GSYM CX_POW;
  GSYM CX_DIV;
  RE_CX;
  real_div;
  GSYM REAL_MUL_LNEG;
  REAL_NEG_SUB;
  GSYM REAL_POW_INV]),3,39,38,37,36,43,51;
            real_le (real_of_num 0)
            (real_neg
            (Re
            (complex_div
             (vector_sub (Cx (real_of_num 1)) (clog (Cx u)))
            (complex_pow (Cx u) 2)))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < u") ASSUME_TAC),3,39,38,37,36,41,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "T") (K ALL_TAC)),3,40,39,38,37,36,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IM_CX; RE_CX])),3,34,33,32,31,30,35;
        real_le (real_of_num 0)
        (real_neg
        (Re
        (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
        (complex_pow z 2)))) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?u. z = Cx(u)") (CHOOSE_THEN SUBST_ALL_TAC)),3,23,22,21,27,26,28,29;
        real_le (real_of_num 0)
        (real_sub (real_add (real_of_num n) (real_of_num 1))
        (real_of_num n)) [54]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,23,22,21,27,26;
        real_le (real_of_num 0)
        (real_neg
        (Re
        (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
        (complex_pow z 2)))) /\
        real_le (real_of_num 0)
        (real_sub (real_add (real_of_num n) (real_of_num 1))
        (real_of_num n)) [55]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,23,22,21,27,26,53,54;
        real_le (real_of_num 0)
        (real_mul
         (real_neg
         (Re
         (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
         (complex_pow z 2))))
        (real_sub (real_add (real_of_num n) (real_of_num 1))
        (real_of_num n))) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),3,23,22,21,27,26,55;
        real_le (real_of_num 0)
        (real_neg
        (Re
        (complex_mul
         (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
         (complex_pow z 2))
        (Cx
        (real_sub (real_add (real_of_num n) (real_of_num 1))
        (real_of_num n)))))) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_MUL_CX; GSYM REAL_MUL_LNEG]),3,23,22,21,27,26,56;
        real_sub
        (real_div (log (real_add (real_of_num n) (real_of_num 1)))
        (real_add (real_of_num n) (real_of_num 1)))
        (real_div (log (real_of_num n)) (real_of_num n)) =
        Re
        (complex_mul
         (complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
         (complex_pow z 2))
        (Cx
        (real_sub (real_add (real_of_num n) (real_of_num 1))
        (real_of_num n))))
        ==> real_le
            (real_div (log (real_add (real_of_num n) (real_of_num 1)))
            (real_add (real_of_num n) (real_of_num 1)))
            (real_div (log (real_of_num n)) (real_of_num n)) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= --x ==> a - b = x ==> a <= b"))),3,23,22,21,27,26,57;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM CX_LOG; GSYM CX_DIV; RE_CX; GSYM CX_SUB]),3,23,22,21,27,26,58;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < &n /\\ &0 < &n + &1") STRIP_ASSUME_TAC),3,23,22,21,24,25;
    (?u.
    (Im u = (real_of_num 0) /\
    real_le (real_of_num n) (Re u) /\
    real_le (Re u) (real_add (real_of_num n) (real_of_num 1))) /\
    real_sub
    (Re
    (complex_div (clog (Cx (real_add (real_of_num n) (real_of_num 1))))
    (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Re (complex_div (clog (Cx (real_of_num n))) (Cx (real_of_num n)))) =
    Re
    (complex_mul
    (complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
    (complex_pow u 2))
    (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (real_of_num n)))))
    ==> real_le
    (real_div (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_div (log (real_of_num n)) (real_of_num n)) [59] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "z:complex")
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),3,20;
    ((!u.
    Im u = (real_of_num 0) /\
    real_le (real_of_num n) (Re u) /\
    real_le (Re u) (real_add (real_of_num n) (real_of_num 1))
    ==> ((\z. complex_div (clog z) z) has_complex_derivative
     complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
     (complex_pow u 2))
    (at u))
    ==> (?u.
    (Im u = (real_of_num 0) /\
     real_le (real_of_num n) (Re u) /\
     real_le (Re u) (real_add (real_of_num n) (real_of_num 1))) /\
    real_sub
    (Re
    (complex_div (clog (Cx (real_add (real_of_num n) (real_of_num 1))))
    (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Re (complex_div (clog (Cx (real_of_num n))) (Cx (real_of_num n)))) =
    Re
    (complex_mul
     (complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
     (complex_pow u 2))
    (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (real_of_num n))))))
    ==> real_le
    (real_div (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_div (log (real_of_num n)) (real_of_num n)) [60]
      by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),3,19,59;
    ((!u.
    Im u = (real_of_num 0) /\
    (real_le (real_of_num n) (Re u) /\
    real_le (Re u) (real_add (real_of_num n) (real_of_num 1)) \/
    real_le (real_add (real_of_num n) (real_of_num 1)) (Re u) /\
    real_le (Re u) (real_of_num n))
    ==> ((\z. complex_div (clog z) z) has_complex_derivative
     complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
     (complex_pow u 2))
    (at u))
    ==> (?u.
    (Im u = (real_of_num 0) /\
     (real_le (real_of_num n) (Re u) /\
      real_le (Re u) (real_add (real_of_num n) (real_of_num 1)) \/
      real_le (real_add (real_of_num n) (real_of_num 1)) (Re u) /\
      real_le (Re u) (real_of_num n))) /\
    real_sub
    (Re
    (complex_div (clog (Cx (real_add (real_of_num n) (real_of_num 1))))
    (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Re (complex_div (clog (Cx (real_of_num n))) (Cx (real_of_num n)))) =
    Re
    (complex_mul
     (complex_div (vector_sub (Cx (real_of_num 1)) (clog u))
     (complex_pow u 2))
    (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (real_of_num n))))))
    ==> real_le
    (real_div (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_div (log (real_of_num n)) (real_of_num n)) [61]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "~(n + &1 <= x /\\ x <= n)")]),3,60;
    ((!u.
    u IN
    closed_segment
    [Cx (real_of_num n),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. complex_div (clog z) z) has_complex_derivative
     (\z.
          complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
          (complex_pow z 2))
     u)
    (at u))
    ==> (?u.
    u IN
    closed_segment
    [Cx (real_of_num n),Cx (real_add (real_of_num n) (real_of_num 1))] /\
    real_sub
    (Re
    ((\z. complex_div (clog z) z)
    (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Re ((\z. complex_div (clog z) z) (Cx (real_of_num n)))) =
    Re
    (complex_mul
     ((\z.
           complex_div (vector_sub (Cx (real_of_num 1)) (clog z))
           (complex_pow z 2))
     u)
    (vector_sub (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (real_of_num n))))))
    ==> real_le
    (real_div (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_div (log (real_of_num n)) (real_of_num n)) [62]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN])),3,61;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z. clog z / z";
     parse_term "\\z. (Cx(&1) - clog(z)) / z pow 2";
     parse_term "Cx(&n)";
     parse_term "Cx(&n + &1)"] COMPLEX_MVT_LINE)),3,62;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An ad-hoc fact about complex n'th roots.                                  *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COMPLEX_ROOT_NONTRIVIAL = Miz3_inline.prove
 (`!a n. 2 <= n ==> ?z. z pow n = a /\ ~(z = Cx(&1))`,
  ("@binding:100/dirichlet.ml:73:4:EXISTS_COMPLEX_ROOT_NONTRIVIAL:0", {miz|forall a n. 2 <= n ==> (exists z. z pow n = a /\ ~(z = Cx (&1)))
proof
  let a be real^2;
  let n be num;
  assume 2 <= n [hyp];
  ~(n = 0) [fact] by (FIRST_ASSUM
    ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE `2 <= n ==> ~(n = 0)`))) THEN FIRST_ASSUM ACCEPT_TAC), hyp;
  cases;
  suppose a = Cx (&0) [case_hyp];
    take Cx (&0);
  qed by (ASM_REWRITE_TAC [COMPLEX_POW_ZERO] THEN CONV_TAC COMPLEX_RING), hyp, fact, case_hyp;
  suppose ~(a = Cx (&0)) [case_hyp2];
    cases;
    suppose a = Cx (&1) [case_hyp3];
      take cexp (Cx (&2) * Cx pi * ii * Cx (&1 / &n));
    qed by ASM_SIMP_TAC
      [COMPLEX_ROOT_UNITY_EQ_1;
      DIVIDES_ONE;
      ARITH_RULE `2 <= n ==> ~(n = 1)`;
      COMPLEX_ROOT_UNITY], hyp, fact, case_hyp3;
    suppose ~(a = Cx (&1)) [case_hyp4];
      exists z. z pow n = a [sufficient2]
      proof
        take cexp (clog a / Cx (&n));
      qed by ASM_SIMP_TAC [GSYM CEXP_N; COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ; CEXP_CLOG], fact, case_hyp2;
      (forall z. ~ ~(z = Cx (&1)) ==> ~(z pow n = a)) /\
      (exists z. z pow n = a) [sufficient] by ASM_SIMP_TAC [COMPLEX_POW_ONE], hyp, fact, case_hyp2, case_hyp4, sufficient2;
    qed by MATCH_MP_TAC
      (MESON []
         `(!x. ~Q x ==> ~P x) /\ (?x. P x) ==> (?x. P x /\ Q x)`), sufficient;
  end;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of a Dirichlet character mod d.                                *)
(* ------------------------------------------------------------------------- *)

let dirichlet_character = new_definition
 `dirichlet_character d (c:num->complex) <=>
        (!n. c(n + d) = c(n)) /\
        (!n. c(n) = Cx(&0) <=> ~coprime(n,d)) /\
        (!m n. c(m * n) = c(m) * c(n))`;;

let DIRICHLET_CHARACTER_PERIODIC = Miz3_inline.prove
 (`!d c n. dirichlet_character d c ==> c(n + d) = c(n)`,
  ("@binding:100/dirichlet.ml:101:4:DIRICHLET_CHARACTER_PERIODIC:0", {miz|forall d c n. dirichlet_character d c ==> c (n + d) = c n by SIMP_TAC [dirichlet_character];
|miz}));;

let DIRICHLET_CHARACTER_EQ_0 = Miz3_inline.prove
 (`!d c n. dirichlet_character d c ==> (c(n) = Cx(&0) <=> ~coprime(n,d))`,
  ("@binding:100/dirichlet.ml:105:4:DIRICHLET_CHARACTER_EQ_0:0", {miz|forall d c n.
    dirichlet_character d c ==> (c n = Cx (&0) <=> ~coprime (n,d)) by SIMP_TAC [dirichlet_character];
|miz}));;

let DIRICHLET_CHARACTER_MUL = Miz3_inline.prove
 (`!d c m n. dirichlet_character d c ==> c(m * n) = c(m) * c(n)`,
  ("@binding:100/dirichlet.ml:109:4:DIRICHLET_CHARACTER_MUL:0", {miz|forall d c m n. dirichlet_character d c ==> c (m * n) = c m * c n by SIMP_TAC [dirichlet_character];
|miz}));;

let DIRICHLET_CHARACTER_EQ_1 = Miz3_inline.prove
 (`!d c. dirichlet_character d c ==> c(1) = Cx(&1)`,
  ("@binding:100/dirichlet.ml:113:4:DIRICHLET_CHARACTER_EQ_1:0", {miz|forall d c. dirichlet_character d c ==> c 1 = Cx (&1)
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c [hyp];
  forall m n. c (m * n) = c m * c n [fact] by MATCH_MP DIRICHLET_CHARACTER_MUL, hyp;
  c 1 = Cx (&0) \/ c 1 = Cx (&1) ==> c 1 = Cx (&1) [sufficient4] by (ASM_SIMP_TAC [DIRICHLET_CHARACTER_EQ_0] THEN MESON_TAC [COPRIME_1; COPRIME_SYM]), hyp;
  c 1 = c 1 * c 1 ==> c 1 = Cx (&1) [sufficient3] by REWRITE_TAC
    [COMPLEX_FIELD `a = a * a <=> a = Cx(&0) \/ a = Cx(&1)`], sufficient4;
  c (1 * 1) = c 1 * c 1 ==> c 1 = Cx (&1) [sufficient2] by CONV_TAC NUM_REDUCE_CONV, hyp, sufficient3;
  (forall m n. c (m * n) = c m * c n) ==> c 1 = Cx (&1) [sufficient] by DISCH_THEN ((o) MP_TAC (repeat (SPEC `1`))), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let DIRICHLET_CHARACTER_POW = Miz3_inline.prove
 (`!d c m n. dirichlet_character d c ==> c(m EXP n) = c(m) pow n`,
  ("@binding:100/dirichlet.ml:122:4:DIRICHLET_CHARACTER_POW:0", {miz|forall d c m n. dirichlet_character d c ==> c (m EXP n) = c m pow n
proof
  let d be num;
  let c be num->real^2;
  let m be num;
  dirichlet_character d c ==> (forall n. c (m EXP n) = c m pow n) [sufficient]
  proof
    assume dirichlet_character d c [hyp];
    c (m EXP 0) = c m pow 0 [base]
    proof
      c 1 = Cx (&1) [sufficient2] by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1], hyp;
    qed by ASM_SIMP_TAC [EXP; complex_pow], hyp, sufficient2;
    now [step]
      let n be num;
      assume c (m EXP n) = c m pow n [hyp2];
      thus c (m EXP SUC n) = c m pow SUC n
      proof
        c (m * m EXP n) = c m * c m pow n [sufficient3] by (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN ASM_REWRITE_TAC []), hyp, hyp2;
      qed by ASM_SIMP_TAC [EXP; complex_pow], hyp, hyp2, sufficient3;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_PERIODIC_GEN = Miz3_inline.prove
 (`!d c m n. dirichlet_character d c ==> c(m * d + n) = c(n)`,
  ("@binding:100/dirichlet.ml:130:4:DIRICHLET_CHARACTER_PERIODIC_GEN:0", {miz|forall d c m n. dirichlet_character d c ==> c (m * d + n) = c n
proof
  forall d c.
      dirichlet_character d c ==> (forall m n. c (m * d + n) = c n) [sufficient]
  proof
    let d be num;
    let c be num->real^2;
    assume dirichlet_character d c [hyp];
    forall n. c (0 * d + n) = c n [base] by REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES];
    now [step]
      let m be num;
      assume forall n. c (m * d + n) = c n [hyp2];
      thus forall n. c (SUC m * d + n) = c n
      proof
        forall n. c ((m * d + d) + n) = c n [sufficient2]
        proof
          let n be num;
          c ((m * d + d) + n) = c (m * d + n) [sufficient3] by (ONCE_REWRITE_TAC [ARITH_RULE `(mk + d) + n:num = (mk + n) + d`] THEN ASM_SIMP_TAC [DIRICHLET_CHARACTER_PERIODIC]), hyp;
        qed by FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]), hyp, hyp2, sufficient3;
      qed by REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_CONG = Miz3_inline.prove
 (`!d c m n.
        dirichlet_character d c /\ (m == n) (mod d) ==> c(m) = c(n)`,
  ("@binding:100/dirichlet.ml:140:4:DIRICHLET_CHARACTER_CONG:0", {miz|forall d c m n.
    dirichlet_character d c /\ (m == n) (mod d) ==> c m = c n
proof
  now [first]
    let q d m n be num;
    let c be num->real^2;
    assume dirichlet_character d c [hyp];
    assume m = q * d + n [hyp2];
    thus c m = c n by ASM_SIMP_TAC [DIRICHLET_CHARACTER_PERIODIC_GEN], hyp, hyp2;
  end;
  now [second]
    let q d m n be num;
    let c be num->real^2;
    assume dirichlet_character d c [hyp3];
    assume n = q * d + m [hyp4];
    thus c m = c n by ASM_SIMP_TAC [DIRICHLET_CHARACTER_PERIODIC_GEN], hyp3, hyp4;
  end;
  forall d c m n.
      dirichlet_character d c /\
      ((exists q. m = q * d + n) \/ (exists q. n = q * d + m))
      ==> c m = c n [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [CONG_CASES], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_ROOT = Miz3_inline.prove
 (`!d c n. dirichlet_character d c /\ coprime(d,n)
           ==> c(n) pow phi(d) = Cx(&1)`,
  ("@binding:100/dirichlet.ml:146:4:DIRICHLET_CHARACTER_ROOT:0", {miz|forall d c n.
    dirichlet_character d c /\ coprime (d,n)
    ==> c n pow phi d = Cx (&1)
proof
  let d be num;
  let c be num->real^2;
  let n be num;
  assume dirichlet_character d c /\ coprime (d,n) [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  coprime (d,n) [part2] by MESON_TAC, hyp;
  exists d'. dirichlet_character d' c /\ (n EXP phi d == 1) (mod d') [sufficient3]
  proof
    take d;
    coprime (n,d) [sufficient5] by ASM_MESON_TAC [COPRIME_SYM], part, part2;
    (n EXP phi d == 1) (mod d) [sufficient4] by MATCH_MP_TAC FERMAT_LITTLE, sufficient5;
  qed by ASM_REWRITE_TAC [], part, part2, sufficient4;
  c (n EXP phi d) = c 1 [sufficient2] by MATCH_MP_TAC DIRICHLET_CHARACTER_CONG, sufficient3;
  c n pow phi d = c 1 [sufficient] by FIRST_ASSUM
    (fun th -> REWRITE_TAC [GSYM (MATCH_MP DIRICHLET_CHARACTER_POW th)]), part, part2, sufficient2;
qed by FIRST_ASSUM ((o) ((o) SUBST1_TAC GSYM) (MATCH_MP DIRICHLET_CHARACTER_EQ_1)), part, part2, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_NORM = Miz3_inline.prove
 (`!d c n. dirichlet_character d c
           ==> norm(c n) = if coprime(d,n) then &1 else &0`,
  ("@binding:100/dirichlet.ml:157:4:DIRICHLET_CHARACTER_NORM:0", {miz|forall d c n.
    dirichlet_character d c
    ==> norm (c n) = (if coprime (d,n) then &1 else &0)
proof
  let d be num;
  let c be num->real^2;
  let n be num;
  assume dirichlet_character d c [hyp];
  cases;
  suppose coprime (d,n) [case_hyp];
    norm (c n) = &1 [reduced]
    proof
      cases;
      suppose d = 0 [case_hyp2];
      qed by ASM_MESON_TAC
        [DIRICHLET_CHARACTER_EQ_1;
        COMPLEX_NORM_CX;
        REAL_ABS_NUM;
        COPRIME_0;
        COPRIME_SYM], hyp, case_hyp, case_hyp2;
      suppose ~(d = 0) [case_hyp3];
        norm (c n) pow phi d = &1 ==> norm (c n) = &1 [sufficient4]
        proof
          assume norm (c n) pow phi d = &1 [hyp2];
          (~(phi d = 0) /\ norm (c n) pow phi d = &1 ==> abs (norm (c n)) = &1)
          ==> norm (c n) = &1 [sufficient5] by (ASM_REWRITE_TAC [REAL_ABS_NORM] THEN ASM_MESON_TAC [PHI_LOWERBOUND_1_STRONG; LE_1]), hyp, case_hyp, case_hyp3, hyp2;
        qed by MP_TAC
          (SPECL [`norm((c:num->complex) n)`; `phi d`]
             REAL_POW_EQ_1_IMP), hyp, case_hyp, case_hyp3, hyp2, sufficient5;
        norm (c n pow phi d) = norm (Cx (&1)) ==> norm (c n) = &1 [sufficient3] by REWRITE_TAC [COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM], sufficient4;
        c n pow phi d = Cx (&1) ==> norm (c n) = &1 [sufficient2] by DISCH_THEN ((o) MP_TAC (AP_TERM `norm:complex->real`)), hyp, case_hyp, case_hyp3, sufficient3;
        (dirichlet_character d c /\ coprime (d,n) ==> c n pow phi d = Cx (&1))
        ==> norm (c n) = &1 [sufficient] by ASM_REWRITE_TAC [], hyp, case_hyp, case_hyp3, sufficient2;
      qed by MP_TAC
        (SPECL
           [`d:num`; `c:num->complex`; `n:num`]
           DIRICHLET_CHARACTER_ROOT), hyp, case_hyp, case_hyp3, sufficient;
    end;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~coprime (d,n) [case_hyp4];
    norm (c n) = &0 [reduced2] by (REWRITE_TAC [COMPLEX_NORM_ZERO] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM]), hyp, case_hyp4;
  qed by REWRITE_TAC, case_hyp4, reduced2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The principal character mod d.                                            *)
(* ------------------------------------------------------------------------- *)

let chi_0 = new_definition
 `chi_0 d n = if coprime(n,d) then Cx(&1) else Cx(&0)`;;

let DIRICHLET_CHARACTER_CHI_0 = Miz3_inline.prove
 (`dirichlet_character d (chi_0 d)`,
  ("@binding:100/dirichlet.ml:184:4:DIRICHLET_CHARACTER_CHI_0:0", {miz|parameter d be num;
dirichlet_character d (chi_0 d)
proof
  (forall n.
       (if coprime (n,d) then Cx (&1) else Cx (&0)) = Cx (&0) <=>
       ~coprime (n,d)) /\
  (forall m n.
       (if coprime (m,d) /\ coprime (n,d) then Cx (&1) else Cx (&0)) =
       (if coprime (m,d) then Cx (&1) else Cx (&0)) *
       (if coprime (n,d) then Cx (&1) else Cx (&0))) [sufficient2] by CONV_TAC COMPLEX_RING;
  (forall n.
       (if coprime (n + d,d) then Cx (&1) else Cx (&0)) =
       (if coprime (n,d) then Cx (&1) else Cx (&0))) /\
  (forall n.
       (if coprime (n,d) then Cx (&1) else Cx (&0)) = Cx (&0) <=>
       ~coprime (n,d)) /\
  (forall m n.
       (if coprime (m * n,d) then Cx (&1) else Cx (&0)) =
       (if coprime (m,d) then Cx (&1) else Cx (&0)) *
       (if coprime (n,d) then Cx (&1) else Cx (&0))) [sufficient] by REWRITE_TAC
    [NUMBER_RULE `coprime(n + d,d) <=> coprime(n,d)`;
    NUMBER_RULE
      `coprime(m * n,d) <=> coprime(m,d) /\ coprime(n,d)`], sufficient2;
qed by REWRITE_TAC [dirichlet_character; chi_0], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_EQ_PRINCIPAL = Miz3_inline.prove
 (`!d c. dirichlet_character d c
         ==> (c = chi_0 d <=> !n. coprime(n,d) ==> c(n) = Cx(&1))`,
  ("@binding:100/dirichlet.ml:191:4:DIRICHLET_CHARACTER_EQ_PRINCIPAL:0", {miz|forall d c.
    dirichlet_character d c
    ==> (c = chi_0 d <=> (forall n. coprime (n,d) ==> c n = Cx (&1)))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c [hyp];
qed by (REWRITE_TAC [FUN_EQ_THM; chi_0] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0]), hyp;
|miz}));;

let DIRICHLET_CHARACTER_NONPRINCIPAL = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ?n. coprime(n,d) /\ ~(c n = Cx(&0)) /\ ~(c n = Cx(&1))`,
  ("@binding:100/dirichlet.ml:197:4:DIRICHLET_CHARACTER_NONPRINCIPAL:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> (exists n. coprime (n,d) /\ ~(c n = Cx (&0)) /\ ~(c n = Cx (&1)))) by MESON_TAC [DIRICHLET_CHARACTER_EQ_PRINCIPAL; DIRICHLET_CHARACTER_EQ_0];
|miz}));;

let DIRICHLET_CHARACTER_0 = Miz3_inline.prove
 (`!c. dirichlet_character 0 c <=> c = chi_0 0`,
  ("@binding:100/dirichlet.ml:202:4:DIRICHLET_CHARACTER_0:0", {miz|forall c. dirichlet_character 0 c <=> c = chi_0 0
proof
  let c be num->real^2;
  dirichlet_character 0 c ==> c = chi_0 0 [forward]
  proof
    assume dirichlet_character 0 c [hyp];
    now [sufficient2]
      let n be num;
      thus c n = (if n = 1 then Cx (&1) else Cx (&0))
      proof
        cases;
        suppose n = 1 [case_hyp];
          c n = Cx (&1) [reduced] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1; DIRICHLET_CHARACTER_EQ_0; COPRIME_0]), hyp, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(n = 1) [case_hyp2];
          c n = Cx (&0) [reduced2] by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1; DIRICHLET_CHARACTER_EQ_0; COPRIME_0], hyp, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    end;
    forall x. c x = (if x = 1 then Cx (&1) else Cx (&0)) [sufficient] by X_GEN_TAC `n:num`, hyp, sufficient2;
  qed by REWRITE_TAC [chi_0; FUN_EQ_THM; COPRIME_0], sufficient;
  c = chi_0 0 ==> dirichlet_character 0 c [backward] by SIMP_TAC [DIRICHLET_CHARACTER_CHI_0];
qed by EQ_TAC, forward, backward;
|miz}));;

let DIRICHLET_CHARACTER_1 = Miz3_inline.prove
 (`!c. dirichlet_character 1 c <=> !n. c n = Cx(&1)`,
  ("@binding:100/dirichlet.ml:210:4:DIRICHLET_CHARACTER_1:0", {miz|forall c. dirichlet_character 1 c <=> (forall n. c n = Cx (&1))
proof
  let c be num->real^2;
  now [forward]
    assume (forall n. c (n + 1) = c n) /\
    (forall n. ~(c n = Cx (&0))) /\
    (forall m n. c (m * n) = c m * c n) [hyp];
    forall n. c (n + 1) = c n [part] by MESON_TAC, hyp;
    forall n. ~(c n = Cx (&0)) [part2] by MESON_TAC, hyp;
    forall m n. c (m * n) = c m * c n [part3] by MESON_TAC, hyp;
    thus forall n. c n = Cx (&1)
    proof
      c (1 * 1) = c 1 * c 1 [fact] by SPECL [`1`; `1`], part3;
      c 1 = Cx (&1) ==> (forall n. c n = Cx (&1)) [sufficient3]
      proof
        assume c 1 = Cx (&1) [hyp2];
        c 0 = Cx (&1) [base]
        proof
          c (0 + 1) = c 0 ==> ~(c 0 = Cx (&0)) ==> c 0 = Cx (&1) [sufficient4] by (ASM_REWRITE_TAC [ARITH] THEN CONV_TAC COMPLEX_RING), hyp2;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `0`))), part, part2, hyp2, sufficient4;
        now [step]
          let n be num;
          assume c n = Cx (&1) [hyp3];
          thus c (SUC n) = Cx (&1) by ASM_REWRITE_TAC [ADD1], part, hyp3;
        end;
      qed by INDUCT_TAC, base, step;
      c (1 * 1) = c 1 * c 1 ==> (forall n. c n = Cx (&1)) [sufficient2] by ASM_REWRITE_TAC
        [ARITH;
        COMPLEX_RING `x = x * x <=> x = Cx(&0) \/ x = Cx(&1)`], part, part2, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
  now [backward]
    assume forall n. c n = Cx (&1) [hyp4];
    thus (forall n. c (n + 1) = c n) /\
    (forall n. ~(c n = Cx (&0))) /\
    (forall m n. c (m * n) = c m * c n) by (ASM_REWRITE_TAC [] THEN CONV_TAC COMPLEX_RING), hyp4;
  end;
  (forall n. c (n + 1) = c n) /\
  (forall n. ~(c n = Cx (&0))) /\
  (forall m n. c (m * n) = c m * c n) <=>
  (forall n. c n = Cx (&1)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [dirichlet_character; COPRIME_1], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ~(d = 0) /\ ~(d = 1)`,
  ("@binding:100/dirichlet.ml:222:4:DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d) ==> ~(d = 0) /\ ~(d = 1)
proof
  let d be num;
  let c be num->real^2;
  cases;
  suppose d = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [DIRICHLET_CHARACTER_0; TAUT `~(p /\ ~p)`], case_hyp;
  suppose ~(d = 0) [case_hyp2];
    dirichlet_character d c /\ ~(c = chi_0 d) ==> ~(d = 1) [sufficient]
    proof
      cases;
      suppose d = 1 [case_hyp3];
      qed by (ASM_REWRITE_TAC [DIRICHLET_CHARACTER_1; chi_0; FUN_EQ_THM; COPRIME_1] THEN CONV_TAC TAUT), case_hyp2, case_hyp3;
      suppose ~(d = 1) [case_hyp4];
      qed by ASM_REWRITE_TAC [DIRICHLET_CHARACTER_1; chi_0; FUN_EQ_THM; COPRIME_1], case_hyp4;
    end;
  qed by ASM_REWRITE_TAC [DIRICHLET_CHARACTER_0; TAUT `~(p /\ ~p)`], case_hyp2, sufficient;
end;
|miz}));;

let DIRICHLET_CHARACTER_ZEROSUM = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> vsum(1..d) c = Cx(&0)`,
  ("@binding:100/dirichlet.ml:231:4:DIRICHLET_CHARACTER_ZEROSUM:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> vsum (1..d) c = Cx (&0)
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  now [sufficient]
    assume ~(d = 0) [hyp2];
    assume ~(d = 1) [hyp3];
    thus vsum (1..d) c = Cx (&0)
    proof
      exists n. coprime (n,d) /\ ~(c n = Cx (&0)) /\ ~(c n = Cx (&1)) [fact] by MATCH_MP DIRICHLET_CHARACTER_NONPRINCIPAL, hyp;
      now [sufficient3]
        let m be num;
        assume coprime (m,d) [hyp4];
        assume ~(c m = Cx (&0)) [hyp5];
        assume ~(c m = Cx (&1)) [hyp6];
        thus vsum (1..d) c = Cx (&0)
        proof
          exists x. x * vsum (1..d) c = vsum (1..d) c /\ ~(x = Cx (&1)) [sufficient4]
          proof
            take c m;
            exists t.
                vsum t (\x. c m * c x) = vsum (1..d) (\x. c m * c x) /\
                vsum t c = vsum (1..d) c /\
                vsum t (\x. c m * c x) = vsum t c [sufficient6]
            proof
              take {n | coprime (n,d) /\ n < d};
              monoidal (+) /\
              coprime (m,d) /\
              (forall x y. (x == y) (mod d) ==> c x = c y) [sufficient10] by (SIMP_TAC [MONOIDAL_VECTOR_ADD] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_CONG]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
              iterate (+) {n | coprime (n,d) /\ n < d} (\x. c (m * x)) =
              iterate (+) {n | coprime (n,d) /\ n < d} c [sufficient9] by MATCH_MP_TAC ITERATE_OVER_COPRIME, sufficient10;
              vsum {n | coprime (n,d) /\ n < d} (\x. c (m * x)) =
              vsum {n | coprime (n,d) /\ n < d} c [sufficient8] by SIMP_TAC [VSUM; PHI_FINITE_LEMMA], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient9;
              vsum {n | coprime (n,d) /\ n < d} (\x. c m * c x) =
              vsum {n | coprime (n,d) /\ n < d} c [sufficient7] by FIRST_ASSUM
                (fun th ->
                   REWRITE_TAC [GSYM (MATCH_MP DIRICHLET_CHARACTER_MUL (CONJUNCT1 th))]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
            qed by REPEAT
              (thenl_ CONJ_TAC
                 [thenl_
                    (then_
                       (then_
                          (then_ (then_ (CONV_TAC SYM_CONV) (MATCH_MP_TAC VSUM_SUPERSET))
                             (SIMP_TAC [SUBSET; IN_NUMSEG; LT_IMP_LE; IN_ELIM_THM]))
                          CONJ_TAC) (X_GEN_TAC `r:num`))
                    [then_
                       (then_
                          (thenl_ (ASM_CASES_TAC `r = 0`)
                             [ALL_TAC; ASM_ARITH_TAC]) (ONCE_REWRITE_TAC [COPRIME_SYM]))
                       (ASM_REWRITE_TAC [COPRIME_0]);
                    thenl_
                      (then_ (ASM_CASES_TAC `coprime(r,d)`)
                         (ASM_REWRITE_TAC []))
                      [thenl_
                         (then_ (ASM_CASES_TAC `r:num = d`)
                            (ASM_REWRITE_TAC [LT_REFL]))
                         [ASM_MESON_TAC [COPRIME_REFL]; ASM_ARITH_TAC];
                      then_ (REWRITE_TAC [COMPLEX_VEC_0])
                        (ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0; COMPLEX_MUL_RZERO])]];
                 ALL_TAC]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
            vsum (1..d) (\x. c m * c x) = vsum (1..d) c [sufficient5] by MATCH_MP_TAC
              (MESON []
                 `!t. vsum t f = vsum s f /\ vsum t g = vsum s g /\ vsum t f = vsum t g
                    ==> vsum s f = vsum s g`), sufficient6;
          qed by ASM_SIMP_TAC [GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
        qed by MATCH_MP_TAC
          (COMPLEX_RING `!x. x * c = c /\ ~(x = Cx(&1)) ==> c = Cx(&0)`), sufficient4;
      end;
      (exists n. coprime (n,d) /\ ~(c n = Cx (&0)) /\ ~(c n = Cx (&1)))
      ==> vsum (1..d) c = Cx (&0) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by FIRST_ASSUM
  ((o) STRIP_ASSUME_TAC
     (MATCH_MP DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL)), hyp, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_ZEROSUM_MUL = Miz3_inline.prove
 (`!d c n. dirichlet_character d c /\ ~(c = chi_0 d)
           ==> vsum(1..d*n) c = Cx(&0)`,
  ("@binding:100/dirichlet.ml:265:4:DIRICHLET_CHARACTER_ZEROSUM_MUL:0", {miz|forall d c n.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> vsum (1..d * n) c = Cx (&0)
proof
  forall d c.
      dirichlet_character d c /\ ~(c = chi_0 d)
      ==> (forall n. vsum (1..d * n) c = Cx (&0)) [sufficient]
  proof
    let d be num;
    let c be num->real^2;
    assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
    vsum (1..d * 0) c = Cx (&0) [base] by REWRITE_TAC [MULT_CLAUSES; VSUM_CLAUSES_NUMSEG; ARITH; COMPLEX_VEC_0];
    now [step]
      let n be num;
      assume vsum (1..d * n) c = Cx (&0) [hyp2];
      thus vsum (1..d * SUC n) c = Cx (&0)
      proof
        forall x. x IN 1..d ==> (\i. c (i + d * n)) x = c x [sufficient8]
        proof
          let x be num;
          assume x IN 1..d [hyp3];
          exists d'. dirichlet_character d' c /\ (x + d * n == x) (mod d') [sufficient10]
          proof
            take d;
          qed by (ASM_REWRITE_TAC [] THEN NUMBER_TAC), hyp, hyp2, hyp3;
          c (x + d * n) = c x [sufficient9] by MATCH_MP_TAC DIRICHLET_CHARACTER_CONG, sufficient10;
        qed by REWRITE_TAC [], sufficient9;
        vsum (1..d) (\i. c (i + d * n)) = vsum (1..d) c [sufficient7] by MATCH_MP_TAC VSUM_EQ, sufficient8;
        vsum (1..d) (\i. c (i + d * n)) = Cx (&0) [sufficient6] by FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP DIRICHLET_CHARACTER_ZEROSUM)), hyp, hyp2, sufficient7;
        vsum (1 + d * n..d + d * n) c = Cx (&0) [sufficient5] by REWRITE_TAC [VSUM_OFFSET], sufficient6;
        vsum (d * n + 1..d * n + d) c = Cx (&0) [sufficient4] by ONCE_REWRITE_TAC [ADD_SYM], sufficient5;
        vsum (1..d * n + d) c = Cx (&0) [sufficient3] by ASM_SIMP_TAC
          [VSUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; COMPLEX_ADD_LID], hyp, hyp2, sufficient4;
        vsum (1..d + d * n) c = Cx (&0) [sufficient2] by ONCE_REWRITE_TAC [ADD_SYM], sufficient3;
      qed by REWRITE_TAC [MULT_CLAUSES; VSUM_CLAUSES_NUMSEG], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let DIRICHLET_CHARACTER_SUM_MOD = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> vsum(1..n) c = vsum(1..(n MOD d)) c`,
  ("@binding:100/dirichlet.ml:278:4:DIRICHLET_CHARACTER_SUM_MOD:0", {miz|parameter n be num;
forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> vsum (1..n) c = vsum (1..n MOD d) c
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  now [sufficient]
    assume ~(d = 0) [hyp2];
    assume ~(d = 1) [hyp3];
    thus vsum (1..n) c = vsum (1..n MOD d) c
    proof
      now [sufficient3]
        assume n MOD d < d [hyp4];
        thus n = n DIV d * d + n MOD d ==> vsum (1..n) c = vsum (1..n MOD d) c
        proof
          forall x. x IN 1..n MOD d ==> (\i. c (i + d * n DIV d)) x = c x [sufficient10]
          proof
            let x be num;
            assume x IN 1..n MOD d [hyp5];
            exists d'. dirichlet_character d' c /\ (x + d * n DIV d == x) (mod d') [sufficient12]
            proof
              take d;
            qed by (ASM_REWRITE_TAC [] THEN CONV_TAC NUMBER_RULE), hyp, hyp2, hyp3, hyp4, hyp5;
            c (x + d * n DIV d) = c x [sufficient11] by MATCH_MP_TAC DIRICHLET_CHARACTER_CONG, sufficient12;
          qed by REWRITE_TAC [], sufficient11;
          vsum (1..n MOD d) (\i. c (i + d * n DIV d)) = vsum (1..n MOD d) c [sufficient9] by MATCH_MP_TAC VSUM_EQ, sufficient10;
          vsum (1 + d * n DIV d..n MOD d + d * n DIV d) c = vsum (1..n MOD d) c [sufficient8] by REWRITE_TAC [VSUM_OFFSET], sufficient9;
          vsum (d * n DIV d + 1..d * n DIV d + n MOD d) c = vsum (1..n MOD d) c [sufficient7] by ONCE_REWRITE_TAC [ADD_SYM], sufficient8;
          vsum (1..d * n DIV d) c +
          vsum (d * n DIV d + 1..d * n DIV d + n MOD d) c =
          vsum (1..n MOD d) c [sufficient6] by ASM_SIMP_TAC [DIRICHLET_CHARACTER_ZEROSUM_MUL; COMPLEX_ADD_LID], hyp, hyp2, hyp3, hyp4, sufficient7;
          vsum (1..n DIV d * d) c +
          vsum (n DIV d * d + 1..n DIV d * d + n MOD d) c =
          vsum (1..n MOD d) c [sufficient5] by ONCE_REWRITE_TAC [MULT_SYM], sufficient6;
          vsum (1..n DIV d * d + n MOD d) c = vsum (1..n MOD d) c [sufficient4] by SIMP_TAC [VSUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`], hyp, hyp2, hyp3, hyp4, sufficient5;
        qed by DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [th]), hyp, hyp2, hyp3, hyp4, sufficient4;
      end;
      n = n DIV d * d + n MOD d /\ n MOD d < d
      ==> vsum (1..n) c = vsum (1..n MOD d) c [sufficient2] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, hyp3, sufficient3;
    qed by FIRST_ASSUM
      ((o) ((o) MP_TAC (SPEC `n:num`)) (MATCH_MP DIVISION)), hyp, hyp2, hyp3, sufficient2;
  end;
qed by FIRST_ASSUM
  ((o) STRIP_ASSUME_TAC
     (MATCH_MP DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the set of characters (later we could get size =  phi(d)).  *)
(* ------------------------------------------------------------------------- *)

let FINITE_DIRICHLET_CHARACTERS = Miz3_inline.prove
 (`!d. FINITE {c | dirichlet_character d c}`,
  ("@binding:100/dirichlet.ml:300:4:FINITE_DIRICHLET_CHARACTERS:0", {miz|forall d. FINITE {c | dirichlet_character d c} by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (thenl_
                             (then_
                                (then_
                                   (then_
                                      (thenl_
                                         (then_ GEN_TAC
                                            (ASM_CASES_TAC
                                               `d = 0`))
                                         [then_
                                            (ASM_SIMP_TAC
                                               [DIRICHLET_CHARACTER_0;
                                               SET_RULE
                                                 `{x | x = a} = {a}`])
                                            (SIMP_TAC [FINITE_RULES]);
                                         ALL_TAC])
                                      (MATCH_MP_TAC FINITE_SUBSET))
                                   (EXISTS_TAC
                                      `IMAGE (\c n. c(n MOD d))
                    {c | (!m. m IN {m | m < d}
                             ==> c(m) IN (Cx(&0) INSERT
                                          {z | z pow (phi d) = Cx(&1)})) /\
                         (!m. ~(m IN {m | m < d})
                              ==> c(m) = Cx(&0))}`))
                                CONJ_TAC)
                             [then_
                                (then_
                                   (then_
                                      (then_ (MATCH_MP_TAC FINITE_IMAGE)
                                         (MATCH_MP_TAC FINITE_FUNSPACE))
                                      (ASM_SIMP_TAC
                                         [FINITE_NUMSEG_LT; FINITE_INSERT]))
                                   (MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY))
                                (ASM_SIMP_TAC [PHI_LOWERBOUND_1_STRONG; LE_1]);
                             ALL_TAC]) (REWRITE_TAC [SUBSET; IN_ELIM_THM]))
                       (X_GEN_TAC `c:num->complex`)) DISCH_TAC)
                 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; IN_INSERT]))
              (EXISTS_TAC
                 `\n:num. if n < d then c(n) else Cx(&0)`))
           (ASM_SIMP_TAC [DIVISION; FUN_EQ_THM])) CONJ_TAC)
     (X_GEN_TAC `m:num`))
  [then_
     (then_ (MATCH_MP_TAC DIRICHLET_CHARACTER_CONG)
        (EXISTS_TAC `d:num`))
     (ASM_MESON_TAC [CONG_MOD; CONG_SYM]);
  ASM_MESON_TAC
    [DIRICHLET_CHARACTER_ROOT; COPRIME_SYM; DIRICHLET_CHARACTER_EQ_0]];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Very basic group structure.                                               *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_MUL_CNJ = Miz3_inline.prove
 (`!d c n. dirichlet_character d c /\ ~(c n = Cx(&0))
           ==> cnj(c n) * c n = Cx(&1) /\ c n * cnj(c n) = Cx(&1)`,
  ("@binding:100/dirichlet.ml:332:4:DIRICHLET_CHARACTER_MUL_CNJ:0", {miz|forall d c n.
    dirichlet_character d c /\ ~(c n = Cx (&0))
    ==> cnj (c n) * c n = Cx (&1) /\ c n * cnj (c n) = Cx (&1)
proof
  let d be num;
  let c be num->real^2;
  let n be num;
  assume dirichlet_character d c /\ ~(c n = Cx (&0)) [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  ~(c n = Cx (&0)) [part2] by MESON_TAC, hyp;
  &0 < (if coprime (d,n) then &1 else &0)
  ==> cnj (c n) / Cx (if coprime (d,n) then &1 else &0) pow 2 = cnj (c n) [sufficient4]
  proof
    cases;
    suppose coprime (d,n) [case_hyp];
      &0 < &1 ==> cnj (c n) / Cx (&1) pow 2 = cnj (c n) [reduced] by (ASM_REWRITE_TAC [REAL_LT_REFL; COMPLEX_POW_ONE] THEN REWRITE_TAC [COMPLEX_DIV_1]), part, part2, case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~coprime (d,n) [case_hyp2];
    qed by ASM_REWRITE_TAC [REAL_LT_REFL; COMPLEX_POW_ONE], case_hyp2;
  end;
  &0 < norm (c n) ==> cnj (c n) / Cx (norm (c n)) pow 2 = cnj (c n) [sufficient3] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM th]), part, part2, sufficient4;
  cnj (c n) / Cx (norm (c n)) pow 2 = cnj (c n) [sufficient2] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM COMPLEX_NORM_NZ])), part, part2, sufficient3;
  inv (c n) = cnj (c n) /\ ~(c n = Cx (&0)) [sufficient] by ASM_REWRITE_TAC [COMPLEX_INV_CNJ], part, part2, sufficient2;
qed by MATCH_MP_TAC
  (COMPLEX_FIELD
     `inv z = w /\ ~(z = Cx(&0)) ==> w * z = Cx(&1) /\ z * w = Cx(&1)`), sufficient;
|miz}));;

let DIRICHLET_CHARACTER_CNJ = Miz3_inline.prove
 (`!d c. dirichlet_character d c ==> dirichlet_character d (\n. cnj(c n))`,
  ("@binding:100/dirichlet.ml:344:4:DIRICHLET_CHARACTER_CNJ:0", {miz|forall d c.
    dirichlet_character d c ==> dirichlet_character d (\n. cnj (c n)) by SIMP_TAC [dirichlet_character; CNJ_MUL; CNJ_EQ_CX];
|miz}));;

let DIRICHLET_CHARACTER_GROUPMUL = Miz3_inline.prove
 (`!d c1 c2. dirichlet_character d c1 /\ dirichlet_character d c2
             ==> dirichlet_character d (\n. c1(n) * c2(n))`,
  ("@binding:100/dirichlet.ml:348:4:DIRICHLET_CHARACTER_GROUPMUL:0", {miz|forall d c1 c2.
    dirichlet_character d c1 /\ dirichlet_character d c2
    ==> dirichlet_character d (\n. c1 n * c2 n) by (SIMP_TAC [dirichlet_character; COMPLEX_ENTIRE] THEN REWRITE_TAC [COMPLEX_MUL_AC]);
|miz}));;

let DIRICHLET_CHARACTER_GROUPINV = Miz3_inline.prove
 (`!d c. dirichlet_character d c ==> (\n. cnj(c n) * c n) = chi_0 d`,
  ("@binding:100/dirichlet.ml:354:4:DIRICHLET_CHARACTER_GROUPINV:0", {miz|forall d c. dirichlet_character d c ==> (\n. cnj (c n) * c n) = chi_0 d
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c [hyp];
  forall x.
      cnj (c x) * c x = (if coprime (x,d) then Cx (&1) else Cx (&0)) [sufficient]
  proof
    let x be num;
    cases;
    suppose coprime (x,d) [case_hyp];
      cnj (c x) * c x = Cx (&1) [reduced] by ASM_MESON_TAC [DIRICHLET_CHARACTER_MUL_CNJ; DIRICHLET_CHARACTER_EQ_0], hyp, case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~coprime (x,d) [case_hyp2];
      cnj (c x) * c x = Cx (&0) [reduced2] by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0; COMPLEX_MUL_RZERO], hyp, case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by REWRITE_TAC [chi_0; FUN_EQ_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Orthogonality relations, a weak version of one first.                     *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_SUM_OVER_NUMBERS = Miz3_inline.prove
 (`!d c. dirichlet_character d c
         ==> vsum (1..d) c = if c = chi_0 d then Cx(&(phi d)) else Cx(&0)`,
  ("@binding:100/dirichlet.ml:365:4:DIRICHLET_CHARACTER_SUM_OVER_NUMBERS:0", {miz|!d c. (dirichlet_character d c
==> vsum (1..d) c = (if c = chi_0 d then Cx (&(phi d)) else Cx (&0)))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c [hyp];
  cases;
  suppose c = chi_0 d [case_hyp];
    forall x.
        (1 <= x /\ x <= d) /\ coprime (x,d) <=>
        0 < x /\ x <= d /\ coprime (x,d) [sufficient12]
    proof
      let x be num;
      cases;
      suppose coprime (x,d) [case_hyp2];
      qed by (ASM_REWRITE_TAC [] THEN ARITH_TAC), case_hyp2;
      suppose ~coprime (x,d) [case_hyp3];
      qed by ASM_REWRITE_TAC [], case_hyp3;
    end;
    {x | x IN 1..d /\ coprime (x,d)} =
    {m | 0 < m /\ m <= d /\ coprime (m,d)} [sufficient11] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG], sufficient12;
    CARD {x | x IN 1..d /\ coprime (x,d)} =
    CARD {m | 0 < m /\ m <= d /\ coprime (m,d)} [sufficient10] by AP_TERM_TAC, sufficient11;
    &(CARD {x | x IN 1..d /\ coprime (x,d)}) =
    &(CARD {m | 0 < m /\ m <= d /\ coprime (m,d)}) [sufficient9] by AP_TERM_TAC, sufficient10;
    Cx (&(CARD {x | x IN 1..d /\ coprime (x,d)})) =
    Cx (&(CARD {m | 0 < m /\ m <= d /\ coprime (m,d)})) [sufficient8] by AP_TERM_TAC, sufficient9;
    &(CARD {x | x IN 1..d /\ coprime (x,d)}) % Cx (&1) =
    Cx (&(CARD {m | 0 < m /\ m <= d /\ coprime (m,d)})) [sufficient7] by REWRITE_TAC [COMPLEX_CMUL; COMPLEX_MUL_RID], sufficient8;
    vsum {x | x IN 1..d /\ coprime (x,d)} (\x. Cx (&1)) = Cx (&(phi d)) [sufficient6] by SIMP_TAC [phi; VSUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG], sufficient7;
    vsum (1..d) (\x. if coprime (x,d) then Cx (&1) else Cx (&0)) =
    Cx (&(phi d)) [sufficient5] by SIMP_TAC [GSYM VSUM_RESTRICT_SET; FINITE_NUMSEG; GSYM COMPLEX_VEC_0], sufficient6;
    vsum (1..d) (\x. chi_0 d x) = Cx (&(phi d)) [sufficient4] by REWRITE_TAC [chi_0], sufficient5;
    vsum (1..d) (chi_0 d) = Cx (&(phi d)) [sufficient3] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX], sufficient4;
    vsum (1..d) (chi_0 d) = Cx (&(phi d)) [sufficient2] by POP_ASSUM (K ALL_TAC), hyp, sufficient3;
    vsum (1..d) (chi_0 d) = Cx (&(phi d)) [sufficient] by FIRST_X_ASSUM SUBST1_TAC, hyp, case_hyp, sufficient2;
    vsum (1..d) c = Cx (&(phi d)) [reduced] by ASM_SIMP_TAC [DIRICHLET_CHARACTER_ZEROSUM], hyp, case_hyp, sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~(c = chi_0 d) [case_hyp4];
  qed by ASM_SIMP_TAC [DIRICHLET_CHARACTER_ZEROSUM], hyp, case_hyp4;
end;
|miz}));;

let DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_WEAK = Miz3_inline.prove
 (`!d n. vsum {c | dirichlet_character d c} (\x. x n) = Cx(&0) \/
         coprime(n,d) /\ !c. dirichlet_character d c ==> c(n) = Cx(&1)`,
  ("@binding:100/dirichlet.ml:381:4:DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_WEAK:0", {miz|!d n. (vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
coprime (n,d) /\ (forall c. dirichlet_character d c ==> c n = Cx (&1)))
proof
  let d n be num;
  cases;
  suppose coprime (n,d) [case_hyp];
    forall c'.
        dirichlet_character d c'
        ==> vsum {c | dirichlet_character d c}
            ((\c. c n) o (\c n. c' n * c n)) =
            vsum {c | dirichlet_character d c} (\c. c n) [first]
    proof
      let c' be num->real^2;
      assume dirichlet_character d c' [hyp];
      forall x y.
          dirichlet_character d x /\
          dirichlet_character d y /\
          (\n. c' n * x n) = (\n. c' n * y n)
          ==> x = y [sufficient3]
      proof
        let x y be num->real^2;
        assume dirichlet_character d x /\
        dirichlet_character d y /\
        (\n. c' n * x n) = (\n. c' n * y n) [hyp2];
        dirichlet_character d x [part] by MESON_TAC, hyp2;
        dirichlet_character d y [part2] by MESON_TAC, hyp2;
        (\n. c' n * x n) = (\n. c' n * y n) [part3] by MESON_TAC, hyp2;
        (\c n. cnj (c' n) * c n) (\n. c' n * x n) =
        (\c n. cnj (c' n) * c n) (\n. c' n * y n) [fact] by AP_TERM `(\c n. cnj(c'(n:num)) * c n)`, part3;
        (forall x'. cnj (c' x') * c' x' * x x' = cnj (c' x') * c' x' * y x')
        ==> (forall x'. x x' = y x') [sufficient5]
        proof
          assume forall x'. cnj (c' x') * c' x' * x x' = cnj (c' x') * c' x' * y x' [hyp3];
          now [sufficient6]
            let m be num;
            thus x m = y m
            proof
              cases;
              suppose coprime (m,d) [case_hyp2];
                cnj (c' m) * c' m * x m = cnj (c' m) * c' m * y m [fact2] by SPEC `m:num`, hyp3;
                cnj (c' m) * c' m = Cx (&1) [sufficient8] by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0; DIRICHLET_CHARACTER_MUL_CNJ], case_hyp, hyp, part, part2, case_hyp2;
                cnj (c' m) * c' m * x m = cnj (c' m) * c' m * y m ==> x m = y m [sufficient7] by MATCH_MP_TAC
                  (COMPLEX_RING
                     `a * b = Cx(&1) ==> a * b * x = a * b * y ==> x = y`), sufficient8;
              qed by MATCH_MP_TAC, sufficient7, fact2;
              suppose ~coprime (m,d) [case_hyp3];
              qed by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_0], case_hyp, hyp, part, part2, hyp3, case_hyp3;
            end;
          end;
        qed by X_GEN_TAC `m:num`, case_hyp, hyp, part, part2, hyp3, sufficient6;
        (\c n. cnj (c' n) * c n) (\n. c' n * x n) =
        (\c n. cnj (c' n) * c n) (\n. c' n * y n)
        ==> x = y [sufficient4] by REWRITE_TAC [FUN_EQ_THM], sufficient5;
      qed by MATCH_MP_TAC, sufficient4, fact;
      (forall x.
           dirichlet_character d x ==> dirichlet_character d (\n. c' n * x n)) /\
      (forall x y.
           dirichlet_character d x /\
           dirichlet_character d y /\
           (\n. c' n * x n) = (\n. c' n * y n)
           ==> x = y) [sufficient2] by ASM_SIMP_TAC [DIRICHLET_CHARACTER_GROUPMUL], case_hyp, hyp, sufficient3;
      FINITE {c | dirichlet_character d c} /\
      (forall x.
           x IN {c | dirichlet_character d c}
           ==> (\c n. c' n * c n) x IN {c | dirichlet_character d c}) /\
      (forall x y.
           x IN {c | dirichlet_character d c} /\
           y IN {c | dirichlet_character d c} /\
           (\c n. c' n * c n) x = (\c n. c' n * c n) y
           ==> x = y) [sufficient] by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM], sufficient2;
    qed by MATCH_MP_TAC VSUM_INJECTION, sufficient;
    (forall c'.
         dirichlet_character d c'
         ==> vsum {c | dirichlet_character d c}
             ((\c. c n) o (\c n. c' n * c n)) =
             vsum {c | dirichlet_character d c} (\c. c n))
    ==> vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
        coprime (n,d) /\
        (forall c. dirichlet_character d c ==> c n = Cx (&1)) [second]
    proof
      (forall c'.
           dirichlet_character d c'
           ==> c' n * vsum {c | dirichlet_character d c} (\x. x n) =
               vsum {c | dirichlet_character d c} (\c. c n))
      ==> vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
          coprime (n,d) /\
          (forall c. dirichlet_character d c ==> c n = Cx (&1)) [sufficient9] by (REWRITE_TAC
        [COMPLEX_RING `a * x = x <=> a = Cx(&1) \/ x = Cx(&0)`] THEN ASM_MESON_TAC []), case_hyp;
    qed by SIMP_TAC [o_DEF; FINITE_DIRICHLET_CHARACTERS; VSUM_COMPLEX_LMUL], case_hyp, sufficient9;
  qed by SUBGOAL_THEN
    `!c'. dirichlet_character d c'
            ==> vsum {c | dirichlet_character d c}
                     ((\c. c(n)) o (\c n. c'(n) * c(n))) =
                vsum {c | dirichlet_character d c} (\c. c(n))`
    MP_TAC, case_hyp, first, second;
  suppose ~coprime (n,d) [case_hyp4];
    forall x. x IN {c | dirichlet_character d c} ==> (\x. x n) x = vec 0 [sufficient12] by ASM_SIMP_TAC [IN_ELIM_THM; COMPLEX_VEC_0; DIRICHLET_CHARACTER_EQ_0], case_hyp4;
    vsum {c | dirichlet_character d c} (\x. x n) = vec 0 [sufficient11] by MATCH_MP_TAC VSUM_EQ_0, sufficient12;
    vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) [sufficient10] by REWRITE_TAC [GSYM COMPLEX_VEC_0], sufficient11;
  qed by DISJ1_TAC, case_hyp4, sufficient10;
end;
|miz}));;

let DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_POS = Miz3_inline.prove
 (`!d n. real(vsum {c | dirichlet_character d c} (\c. c n)) /\
         &0 <= Re(vsum {c | dirichlet_character d c} (\c. c n))`,
  ("@binding:100/dirichlet.ml:412:4:DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_POS:0", {miz|!d n. (real (vsum {c | dirichlet_character d c} (\c. c n)) /\
&0 <= Re (vsum {c | dirichlet_character d c} (\c. c n)))
proof
  now [sufficient2]
    let d n be num;
    thus vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
    coprime (n,d) /\ (forall c. dirichlet_character d c ==> c n = Cx (&1))
    ==> real (vsum {c | dirichlet_character d c} (\c. c n)) /\
        &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n))
    proof
      now [first]
        assume vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) [hyp];
        thus real (vsum {c | dirichlet_character d c} (\c. c n)) /\
        &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n)) by ASM_REWRITE_TAC [REAL_CX; RE_CX; REAL_LE_REFL], hyp;
      end;
      now [second]
        assume coprime (n,d) [hyp2];
        assume forall c. dirichlet_character d c ==> c n = Cx (&1) [hyp3];
        thus real (vsum {c | dirichlet_character d c} (\c. c n)) /\
        &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n))
        proof
          thus real (vsum {c | dirichlet_character d c} (\c. c n))
          proof
            FINITE {c | dirichlet_character d c} /\
            (forall a. a IN {c | dirichlet_character d c} ==> real ((\c. c n) a)) [sufficient5] by ASM_SIMP_TAC [FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM; REAL_CX; RE_CX], hyp3;
          qed by MATCH_MP_TAC REAL_VSUM, sufficient5;
          thus &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n))
          proof
            forall x. x IN {c | dirichlet_character d c} ==> &0 <= (\x. Re (x n)) x [sufficient4] by (ASM_SIMP_TAC [FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM; REAL_CX; RE_CX] THEN REWRITE_TAC [REAL_POS]), hyp2, hyp3;
            &0 <= sum {c | dirichlet_character d c} (\x. Re (x n)) [sufficient3] by MATCH_MP_TAC SUM_POS_LE, sufficient4;
          qed by SIMP_TAC [FINITE_DIRICHLET_CHARACTERS; RE_VSUM], hyp2, hyp3, sufficient3;
        end;
      end;
    qed by STRIP_TAC, first, second;
  end;
  (forall d n.
       vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
       coprime (n,d) /\
       (forall c. dirichlet_character d c ==> c n = Cx (&1)))
  ==> (forall d n.
           real (vsum {c | dirichlet_character d c} (\c. c n)) /\
           &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n))) [sufficient] by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_WEAK, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A somewhat gruesome lemma about extending a character from a subgroup.    *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_EXTEND_FROM_SUBGROUP = Miz3_inline.prove
 (`!f h a d.
        h SUBSET {x | x < d /\ coprime(x,d)} /\
        (1 IN h) /\
        (!x y. x IN h /\ y IN h ==> ((x * y) MOD d) IN h) /\
        (!x. x IN h ==> ?y. y IN h /\ (x * y == 1) (mod d)) /\
        (!x. x IN h ==> ~(f x = Cx(&0))) /\
        (!x y. x IN h /\ y IN h
                 ==> f((x * y) MOD d) = f(x) * f(y)) /\
        a IN {x | x < d /\ coprime(x,d)} DIFF h
        ==> ?f' h'. (a INSERT h) SUBSET h' /\
                    h' SUBSET {x | x < d /\ coprime(x,d)} /\
                    (!x. x IN h ==> f'(x) = f(x)) /\
                    ~(f' a = Cx(&1)) /\
                    1 IN h' /\
                    (!x y. x IN h' /\ y IN h' ==> ((x * y) MOD d) IN h') /\
                    (!x. x IN h' ==> ?y. y IN h' /\ (x * y == 1) (mod d)) /\
                    (!x. x IN h' ==> ~(f' x = Cx(&0))) /\
                    (!x y. x IN h' /\ y IN h'
                           ==> f'((x * y) MOD d) = f'(x) * f'(y))`,
  ("@binding:100/dirichlet.ml:429:4:CHARACTER_EXTEND_FROM_SUBGROUP:0", {miz|!f h a d. (h SUBSET {x | x < d /\ coprime (x,d)} /\
1 IN h /\
(forall x y. x IN h /\ y IN h ==> (x * y) MOD d IN h) /\
(forall x. x IN h ==> (exists y. y IN h /\ (x * y == 1) (mod d))) /\
(forall x. x IN h ==> ~(f x = Cx (&0))) /\
(forall x y. x IN h /\ y IN h ==> f ((x * y) MOD d) = f x * f y) /\
a IN {x | x < d /\ coprime (x,d)} DIFF h
==> (exists f' h'.
         a INSERT h SUBSET h' /\
         h' SUBSET {x | x < d /\ coprime (x,d)} /\
         (forall x. x IN h ==> f' x = f x) /\
         ~(f' a = Cx (&1)) /\
         1 IN h' /\
         (forall x y. x IN h' /\ y IN h' ==> (x * y) MOD d IN h') /\
         (forall x.
              x IN h' ==> (exists y. y IN h' /\ (x * y == 1) (mod d))) /\
         (forall x. x IN h' ==> ~(f' x = Cx (&0))) /\
         (forall x y.
              x IN h' /\ y IN h' ==> f' ((x * y) MOD d) = f' x * f' y))) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (thenl_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (thenl_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (then_
                                                     (thenl_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    thenl_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [IN_ELIM_THM;
                                                                    IN_DIFF;
                                                                    SUBSET])
                                                                    (REPEAT
                                                                    STRIP_TAC))
                                                                    (SUBGOAL_THEN
                                                                    `1 < d`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    (MATCH_MP
                                                                    LT_IMP_LE))))
                                                                    (SUBGOAL_THEN
                                                                    `?m x. 0 < m /\ x IN h /\ (a EXP m == x) (mod d)`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `phi d`;
                                                                    `1`])
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [PHI_LOWERBOUND_1_STRONG;
                                                                    LE_1];
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    FERMAT_LITTLE))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (SUBGOAL_THEN
                                                                    `!x s. x IN h ==> ((x EXP s) MOD d) IN h`
                                                                    ASSUME_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [RIGHT_FORALL_IMP_THM])
                                                                    GEN_TAC)
                                                                    DISCH_TAC)
                                                                    INDUCT_TAC)
                                                                    (ASM_SIMP_TAC
                                                                    [EXP;
                                                                    MOD_LT]))
                                                                    (SUBGOAL_THEN
                                                                    `((x * (x EXP s) MOD d) MOD d) IN h`
                                                                    MP_TAC))
                                                                    (ASM_MESON_TAC
                                                                    [MOD_MULT_RMOD;
                                                                    ASSUME
                                                                    `1 <= d`;
                                                                    LE_1]);
                                                                    ALL_TAC])
                                                                    (
                                                                    GEN_REWRITE_TAC
                                                                    LAND_CONV
                                                                    [num_WOP]))
                                                                 (DISCH_THEN
                                                                    (
                                                                    X_CHOOSE_THEN
                                                                    `m:num`
                                                                    MP_TAC)))
                                                              (DISCH_THEN
                                                                 (CONJUNCTS_THEN2
                                                                    (
                                                                    X_CHOOSE_THEN
                                                                    `am:num`
                                                                    STRIP_ASSUME_TAC)
                                                                    MP_TAC)))
                                                           (FIRST_ASSUM
                                                              ((o)
                                                                 DISJ_CASES_TAC
                                                                 (MATCH_MP
                                                                    (
                                                                    ARITH_RULE
                                                                    `0 < m ==> m = 1 \/ 2 <= m`)))))
                                                        [then_
                                                           (then_
                                                              (then_
                                                                 (FIRST_X_ASSUM
                                                                    SUBST_ALL_TAC)
                                                                 (UNDISCH_TAC
                                                                    `(a EXP 1 == am) (mod d)`))
                                                              (ASM_SIMP_TAC
                                                                 [EXP_1;
                                                                 GSYM
                                                                   CONG_MOD_LT;
                                                                 MOD_LT]))
                                                           (ASM_MESON_TAC []);
                                                        ALL_TAC])
                                                     (DISCH_THEN
                                                        ((o)
                                                           ((o) MP_TAC
                                                              (GEN
                                                                 `r:num`))
                                                           (SPEC
                                                              `r MOD m`))))
                                                  (ASM_SIMP_TAC
                                                     [DIVISION;
                                                     LE_1;
                                                     NOT_EXISTS_THM]))
                                               (REWRITE_TAC
                                                  [TAUT
                                                     `~(a /\ b /\ c) <=> b /\ c ==> ~a`]))
                                            DISCH_TAC)
                                         (SUBGOAL_THEN
                                            `!r x. x IN h /\ (a EXP r == x) (mod d) ==> m divides r`
                                            ASSUME_TAC))
                                      [then_
                                         (thenl_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (ASM_SIMP_TAC
                                                                    [DIVIDES_MOD;
                                                                    LE_1]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    ARITH_RULE
                                                                    `n = 0 <=> ~(0 < n)`]))
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC))
                                                                    (EXISTS_TAC
                                                                    `(a EXP (r MOD m)) MOD d`))
                                                                    (ASM_SIMP_TAC
                                                                    [CONG_RMOD;
                                                                    LE_1;
                                                                    CONG_REFL]))
                                                                    (UNDISCH_TAC
                                                                    `!x. x IN h ==> (?y. y IN h /\ (x * y == 1) (mod d))`))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `(a EXP (m * r DIV m)) MOD d`))))
                                                                    ANTS_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    EXP_EXP])
                                                                    (SUBGOAL_THEN
                                                                    `(a EXP m) EXP (r DIV m) MOD d = (am EXP (r DIV m)) MOD d`
                                                                    (fun th
                                                                    ->
                                                                    ASM_SIMP_TAC
                                                                    [th])))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    GSYM CONG;
                                                                    LE_1]))
                                                                    (ASM_SIMP_TAC
                                                                    [CONG_LMOD;
                                                                    CONG_EXP;
                                                                    LE_1]);
                                                                    ALL_TAC])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `y:num`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (UNDISCH_TAC
                                                                    `(a EXP r == x) (mod d)`))
                                                                    (
                                                                    MP_TAC
                                                                    (SPECL
                                                                    [
                                                                    `r:num`;
                                                                    `m:num`]
                                                                    DIVISION)))
                                                                 (ASM_SIMP_TAC
                                                                    [LE_1]))
                                                              (DISCH_THEN
                                                                 (fun th ->
                                                                    GEN_REWRITE_TAC
                                                                    ((o)
                                                                    LAND_CONV
                                                                    ONCE_DEPTH_CONV)
                                                                    [th])))
                                                           (ONCE_REWRITE_TAC
                                                              [MULT_SYM]))
                                                        (REWRITE_TAC
                                                           [EXP_ADD]))
                                                     (DISCH_THEN
                                                        ((o)
                                                           ((o) MP_TAC
                                                              (SPEC
                                                                 `y:num`))
                                                           (MATCH_MP
                                                              (NUMBER_RULE
                                                                 `!a. (x:num == y) (mod n) ==> (a * x == a * y) (mod n)`)))))
                                                  (DISCH_THEN
                                                     ((o) MP_TAC
                                                        (MATCH_MP
                                                           (NUMBER_RULE
                                                              `(y * e * a == z) (mod n)
      ==> (e * y == 1) (mod n) ==> (a == z) (mod n)`)))))
                                               ANTS_TAC)
                                            [then_
                                               (then_
                                                  (MATCH_MP_TAC CONG_TRANS)
                                                  (EXISTS_TAC
                                                     `a EXP (m * r DIV m) MOD d * y`))
                                               (ASM_SIMP_TAC
                                                  [CONG_MULT;
                                                  CONG_REFL;
                                                  CONG_RMOD;
                                                  LE_1]);
                                            ALL_TAC])
                                         (ASM_SIMP_TAC [CONG; LE_1]);
                                      ALL_TAC])
                                   (MP_TAC
                                      (SPECL
                                         [`(f:num->complex) am`;
                                         `m:num`]
                                         EXISTS_COMPLEX_ROOT_NONTRIVIAL)))
                                (ASM_SIMP_TAC []))
                             (DISCH_THEN
                                (X_CHOOSE_THEN `z:complex`
                                   STRIP_ASSUME_TAC)))
                          (SUBGOAL_THEN
                             `?g. !x k. x IN h ==> g((x * a EXP k) MOD d) = f(x) * z pow k`
                             MP_TAC))
                       [then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (thenl_
                                            (then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (thenl_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [
                                                                    MESON []
                                                                    `(?g. !x a. p x ==> g(f a x) = h a x) <=>
                         (?g. !y x a. p x /\ f a x = y ==> g y = h a x)`])
                                                                    (REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    SKOLEM_THM]))
                                                                    (REWRITE_TAC
                                                                    [
                                                                    MESON []
                                                                    `(!y. ?z. !x k. p x /\ f x k = y ==> z = g x k) <=>
      (!x k x' k'. p x /\ p x' /\ f x k = f x' k' ==> g x k = g x' k')`]))
                                                                    (ONCE_REWRITE_TAC
                                                                    [
                                                                    MESON []
                                                                    `(!x k y j. P x k y j) <=> (!k j x y. P x k y j)`]))
                                                                    (MATCH_MP_TAC
                                                                    WLOG_LE))
                                                                    CONJ_TAC)
                                                                    [
                                                                    MESON_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `k:num`;
                                                                    `j:num`]))
                                                                    DISCH_TAC)
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `x:num`;
                                                                    `y:num`]))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    GSYM CONG;
                                                                    LE_1]))
                                                                    STRIP_TAC)
                                                                    (UNDISCH_TAC
                                                                    `k:num <= j`))
                                                                    (REWRITE_TAC
                                                                    [LE_EXISTS]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `i:num`
                                                                    SUBST_ALL_TAC)))
                                                                    (ONCE_REWRITE_TAC
                                                                    [ADD_SYM]))
                                                                    (REWRITE_TAC
                                                                    [COMPLEX_POW_ADD;
                                                                    COMPLEX_MUL_ASSOC]))
                                                                    AP_THM_TAC)
                                                                    AP_TERM_TAC)
                                                                    (SUBGOAL_THEN
                                                                    `m divides i`
                                                                    MP_TAC))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (FIRST_X_ASSUM
                                                                    MATCH_MP_TAC)
                                                                    (UNDISCH_TAC
                                                                    `!x. x IN h ==> (?y. y IN h /\ (x * y == 1) (mod d))`))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `y:num`))))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `z:num`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (EXISTS_TAC
                                                                    `(z * x) MOD d`))
                                                                    (ASM_SIMP_TAC
                                                                    [CONG_RMOD;
                                                                    LE_1]))
                                                                    (MATCH_MP_TAC
                                                                    CONG_MULT_LCANCEL))
                                                                    (EXISTS_TAC
                                                                    `y * a EXP k`))
                                                                    (REWRITE_TAC
                                                                    [COPRIME_LMUL]))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [COPRIME_EXP;
                                                                    COPRIME_SYM];
                                                                    ALL_TAC])
                                                                    (UNDISCH_TAC
                                                                    `(x * a EXP k == y * a EXP (k + i)) (mod d)`))
                                                                    (REWRITE_TAC
                                                                    [EXP_ADD]))
                                                                    (UNDISCH_TAC
                                                                    `(y * z == 1) (mod d)`))
                                                                    (CONV_TAC
                                                                    NUMBER_RULE);
                                                                    ALL_TAC])
                                                                    (REWRITE_TAC
                                                                    [divides]))
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `r:num`
                                                                    SUBST_ALL_TAC)))
                                                                    (ASM_REWRITE_TAC
                                                                    [
                                                                    GSYM
                                                                    COMPLEX_POW_POW]))
                                                                    (MATCH_MP_TAC
                                                                    EQ_TRANS))
                                                                    (
                                                                    EXISTS_TAC
                                                                    `f((y * (am EXP r) MOD d) MOD d):complex`))
                                                                 CONJ_TAC)
                                                              [then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    AP_TERM_TAC
                                                                    (CONV_TAC
                                                                    SYM_CONV))
                                                                    (ASM_SIMP_TAC
                                                                    [CONG_MOD_LT]))
                                                                    (MATCH_MP_TAC
                                                                    CONG_TRANS))
                                                                    (EXISTS_TAC
                                                                    `y * (a EXP m) EXP r`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    CONG_MULT)
                                                                    (ASM_SIMP_TAC
                                                                    [CONG_MULT;
                                                                    CONG_LMOD;
                                                                    CONG_REFL;
                                                                    LE_1]))
                                                                    (MATCH_MP_TAC
                                                                    CONG_EXP))
                                                                    (ASM_MESON_TAC
                                                                    [CONG_SYM]);
                                                                    ALL_TAC])
                                                                    (MATCH_MP_TAC
                                                                    CONG_MULT_LCANCEL))
                                                                    (EXISTS_TAC
                                                                    `a EXP k`))
                                                                    CONJ_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [COPRIME_EXP;
                                                                    COPRIME_SYM];
                                                                    ALL_TAC])
                                                                    (UNDISCH_TAC
                                                                    `(x * a EXP k == y * a EXP (k + m * r)) (mod d)`))
                                                                    (
                                                                    REWRITE_TAC
                                                                    [EXP_ADD;
                                                                    EXP_EXP]))
                                                                 (CONV_TAC
                                                                    NUMBER_RULE);
                                                              ALL_TAC])
                                                           (ASM_SIMP_TAC []))
                                                        AP_TERM_TAC)
                                                     (SPEC_TAC
                                                        (`r:num`,
                                                          `s:num`)))
                                                  INDUCT_TAC)
                                               (ASM_SIMP_TAC
                                                  [EXP;
                                                  MOD_LT;
                                                  complex_pow;
                                                  COMPLEX_MUL_RID]))
                                            [then_
                                               (then_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (UNDISCH_TAC
                                                                 `!x y. x IN h /\ y IN h ==> f ((x * y) MOD d):complex = f x * f y`)
                                                              (DISCH_THEN
                                                                 ((o) MP_TAC
                                                                    (
                                                                    SPECL
                                                                    [
                                                                    `1`;
                                                                    `1`]))))
                                                           (ASM_SIMP_TAC
                                                              [MULT_CLAUSES;
                                                              MOD_LT]))
                                                        (UNDISCH_TAC
                                                           `!x:num. x IN h ==> ~(f x = Cx (&0))`))
                                                     (DISCH_THEN
                                                        ((o) MP_TAC
                                                           (SPEC
                                                              `1`))))
                                                  (ASM_REWRITE_TAC []))
                                               (CONV_TAC COMPLEX_RING);
                                            ALL_TAC]) (MATCH_MP_TAC EQ_TRANS))
                                      (EXISTS_TAC
                                         `f((am * (am EXP s) MOD d) MOD d):complex`))
                                   CONJ_TAC) [ALL_TAC; ASM_SIMP_TAC []])
                             AP_TERM_TAC)
                          (ASM_SIMP_TAC
                             [MOD_MULT_RMOD;
                             ASSUME `1 <= d`;
                             LE_1]);
                       ALL_TAC]) (MATCH_MP_TAC MONO_EXISTS))
                 (X_GEN_TAC `g:num->complex`))
              (DISCH_THEN (LABEL_TAC "*")))
           (EXISTS_TAC
              `{(x * a EXP k) MOD d | x IN h /\ k IN (:num)}`))
        (REWRITE_TAC [])) (REPEAT CONJ_TAC))
  [then_
     (thenl_
        (then_
           (then_
              (then_ (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT; IN_UNIV])
                 (X_GEN_TAC `x:num`)) STRIP_TAC)
           (ASM_REWRITE_TAC []))
        [MAP_EVERY EXISTS_TAC [`1`; `1`];
        MAP_EVERY EXISTS_TAC [`x:num`; `0`]])
     (ASM_SIMP_TAC [EXP_1; MULT_CLAUSES; EXP; MOD_LT]);
  then_
    (then_
       (then_
          (then_
             (then_ (REWRITE_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM])
                (MAP_EVERY X_GEN_TAC
                   [`y:num`;
                   `x:num`;
                   `k:num`])) STRIP_TAC)
          (FIRST_X_ASSUM SUBST_ALL_TAC))
       (ASM_SIMP_TAC [DIVISION; LE_1; COPRIME_LMOD; COPRIME_LMUL]))
    (ASM_MESON_TAC [COPRIME_EXP; COPRIME_SYM]);
  then_
    (then_ (then_ (X_GEN_TAC `x:num`) DISCH_TAC)
       (REMOVE_THEN "*"
          ((o) MP_TAC (SPECL [`x:num`; `0`]))))
    (ASM_SIMP_TAC [MOD_LT; EXP; MULT_CLAUSES; complex_pow; COMPLEX_MUL_RID]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (REMOVE_THEN "*"
                      ((o) MP_TAC (SPECL [`1`; `1`])))
                   (ASM_SIMP_TAC [EXP_1; MULT_CLAUSES; MOD_LT; COMPLEX_POW_1]))
                (UNDISCH_TAC
                   `!x y. x IN h /\ y IN h ==> f ((x * y) MOD d) = f x * f y`))
             (DISCH_THEN
                ((o) MP_TAC (SPECL [`1`; `1`]))))
          (ASM_SIMP_TAC [MULT_CLAUSES; MOD_LT]))
       (UNDISCH_TAC `~(z = Cx(&1))`)) (CONV_TAC COMPLEX_RING);
  then_
    (then_ (REWRITE_TAC [IN_ELIM_THM; IN_UNIV])
       (MAP_EVERY EXISTS_TAC [`1`; `0`]))
    (ASM_SIMP_TAC [EXP; MULT_CLAUSES; MOD_LT]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (REWRITE_TAC
                         [IN_ELIM_THM; IN_UNIV; LEFT_AND_EXISTS_THM])
                      (REWRITE_TAC
                         [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]))
                   (MAP_EVERY X_GEN_TAC
                      [`r:num`;
                      `s:num`;
                      `x:num`;
                      `k:num`;
                      `y:num`;
                      `j:num`])) STRIP_TAC)
             (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)))
          (MAP_EVERY EXISTS_TAC
             [`(x * y) MOD d`; `j + k:num`]))
       (ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD; LE_1]))
    (REWRITE_TAC [EXP_ADD; MULT_AC]);
  then_
    (then_
       (then_
          (then_
             (thenl_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (then_
                                  (thenl_
                                     (then_
                                        (then_
                                           (then_
                                              (thenl_
                                                 (then_
                                                    (then_
                                                       (then_
                                                          (then_
                                                             (then_
                                                                (then_
                                                                   (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (REWRITE_TAC
                                                                    [IN_ELIM_THM;
                                                                    IN_UNIV;
                                                                    LEFT_IMP_EXISTS_THM])
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `y:num`;
                                                                    `x:num`;
                                                                    `k:num`]))
                                                                    STRIP_TAC)
                                                                    (FIRST_X_ASSUM
                                                                    SUBST_ALL_TAC))
                                                                    (UNDISCH_TAC
                                                                    `!x. x IN h ==> (?y. y IN h /\ (x * y == 1) (mod d))`))
                                                                   (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (SPEC
                                                                    `x:num`))))
                                                                (ASM_REWRITE_TAC
                                                                   []))
                                                             (DISCH_THEN
                                                                (X_CHOOSE_THEN
                                                                   `z:num`
                                                                   STRIP_ASSUME_TAC)))
                                                          (EXISTS_TAC
                                                             `(z * a EXP ((phi d - 1) * k)) MOD d`))
                                                       (REWRITE_TAC
                                                          [LEFT_EXISTS_AND_THM]))
                                                    CONJ_TAC)
                                                 [ASM_MESON_TAC []; ALL_TAC])
                                              (MATCH_MP_TAC CONG_TRANS))
                                           (EXISTS_TAC
                                              `(x * a EXP k) * (z * a EXP ((phi d - 1) * k))`))
                                        CONJ_TAC)
                                     [then_ (MATCH_MP_TAC CONG_MULT)
                                        (ASM_SIMP_TAC [CONG_MOD; LE_1]);
                                     ALL_TAC])
                                  (ONCE_REWRITE_TAC
                                     [ARITH_RULE
                                        `(x * a) * (z * ak):num = (x * z) * (a * ak)`]))
                               (GEN_REWRITE_TAC LAND_CONV
                                  [ARITH_RULE `1 = 1 * 1`]))
                            (MATCH_MP_TAC CONG_MULT)) (ASM_REWRITE_TAC []))
                      (REWRITE_TAC [GSYM EXP_ADD]))
                   (SUBGOAL_THEN
                      `k + (phi d - 1) * k = phi(d) * k`
                      SUBST1_TAC))
                [then_
                   (then_
                      (then_
                         (REWRITE_TAC
                            [ARITH_RULE
                               `k + a * k = (a + 1) * k`])
                         AP_THM_TAC) AP_TERM_TAC)
                   (ASM_SIMP_TAC [SUB_ADD; PHI_LOWERBOUND_1_STRONG]);
                ALL_TAC]) (REWRITE_TAC [GSYM EXP_EXP]))
          (SUBST1_TAC (SYM (SPEC `k:num` EXP_ONE))))
       (MATCH_MP_TAC CONG_EXP)) (ASM_SIMP_TAC [FERMAT_LITTLE]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_ (REWRITE_TAC [IN_ELIM_THM; IN_UNIV])
                            (REPEAT GEN_TAC)) STRIP_TAC)
                      (ASM_SIMP_TAC [COMPLEX_ENTIRE; COMPLEX_POW_EQ_0]))
                   (UNDISCH_TAC
                      `!x:num. x IN h ==> ~(f x = Cx (&0))`))
                (DISCH_THEN ((o) MP_TAC (SPEC `am:num`))))
             (ASM_REWRITE_TAC []))
          (SUBST1_TAC (SYM (ASSUME `z pow m = f(am:num)`))))
       (REWRITE_TAC [COMPLEX_POW_EQ_0])) (ASM_SIMP_TAC [LE_1]);
  then_
    (then_
       (thenl_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (REWRITE_TAC
                                  [IN_ELIM_THM; IN_UNIV; LEFT_AND_EXISTS_THM])
                               (REWRITE_TAC
                                  [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]))
                            (MAP_EVERY X_GEN_TAC
                               [`r:num`;
                               `s:num`;
                               `x:num`;
                               `k:num`;
                               `y:num`;
                               `j:num`])) STRIP_TAC)
                      (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)))
                   (MATCH_MP_TAC EQ_TRANS))
                (EXISTS_TAC
                   `g(((x * y) MOD d * a EXP (k + j)) MOD d):complex`))
             CONJ_TAC)
          [then_
             (then_ AP_TERM_TAC
                (ASM_SIMP_TAC [MOD_MULT_LMOD; MOD_MULT_RMOD; LE_1]))
             (REWRITE_TAC [EXP_ADD; MULT_AC]);
          ALL_TAC]) (ASM_SIMP_TAC []))
    (REWRITE_TAC [COMPLEX_POW_ADD; COMPLEX_MUL_AC])];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the key result that we can find a distinguishing character.         *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_DISCRIMINATOR = Miz3_inline.prove
 (`!d n. 1 < d /\ ~((n == 1) (mod d))
          ==> ?c. dirichlet_character d c /\ ~(c n = Cx(&1))`,
  ("@binding:100/dirichlet.ml:660:4:DIRICHLET_CHARACTER_DISCRIMINATOR:0", {miz|!d n. (1 < d /\ ~(n == 1) (mod d)
==> (exists c. dirichlet_character d c /\ ~(c n = Cx (&1)))) by thenl_
  (then_
     (then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (thenl_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (thenl_
                                                  (then_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (thenl_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (REPEAT
                                                                    STRIP_TAC)
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    ASSUME_TAC
                                                                    (MATCH_MP
                                                                    LT_IMP_LE))))
                                                                    (ASM_CASES_TAC
                                                                    `coprime(n,d)`))
                                                                    [ALL_TAC;
                                                                    then_
                                                                    (then_
                                                                    (EXISTS_TAC
                                                                    `chi_0 d`)
                                                                    (ASM_REWRITE_TAC
                                                                    [DIRICHLET_CHARACTER_CHI_0;
                                                                    chi_0]))
                                                                    (CONV_TAC
                                                                    COMPLEX_RING)])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `\n:num. Cx(&1)`;
                                                                    `{1}`;
                                                                    `n MOD d`;
                                                                    `d:num`]
                                                                    CHARACTER_EXTEND_FROM_SUBGROUP)))
                                                                    (ASM_SIMP_TAC
                                                                    [IN_SING;
                                                                    IN_ELIM_THM;
                                                                    IN_DIFF]))
                                                                    ANTS_TAC)
                                                                 [then_
                                                                    (
                                                                    ASM_SIMP_TAC
                                                                    [SUBSET;
                                                                    MULT_CLAUSES;
                                                                    MOD_LT;
                                                                    LE_1;
                                                                    IN_SING;
                                                                    IN_ELIM_THM;
                                                                    DIVISION;
                                                                    COPRIME_LMOD;
                                                                    CONG_MOD_LT;
                                                                    COMPLEX_MUL_LID;
                                                                    CX_INJ;
                                                                    REAL_OF_NUM_EQ;
                                                                    ARITH])
                                                                    (
                                                                    ASM_MESON_TAC
                                                                    [COPRIME_1;
                                                                    COPRIME_SYM;
                                                                    CONG_REFL]);
                                                                 ALL_TAC])
                                                              (REWRITE_TAC
                                                                 [LEFT_IMP_EXISTS_THM]))
                                                           (MAP_EVERY
                                                              X_GEN_TAC
                                                              [`f0:num->complex`;
                                                              `h0:num->bool`]))
                                                        STRIP_TAC)
                                                     (SUBGOAL_THEN
                                                        `!m. m <= CARD {x | x < d /\ coprime(x,d)}
        ==> ?f h. h SUBSET {x | x < d /\ coprime(x,d)} /\
                 (1 IN h) /\ (n MOD d) IN h /\
                 (!x y. x IN h /\ y IN h ==> ((x * y) MOD d) IN h) /\
                 (!x. x IN h ==> ?y. y IN h /\ (x * y == 1) (mod d)) /\
                 ~(f(n MOD d) = Cx(&1)) /\
                 (!x. x IN h ==> ~(f x = Cx(&0))) /\
                 (!x y. x IN h /\ y IN h
                          ==> f((x * y) MOD d) = f(x) * f(y)) /\
                 m <= CARD h`
                                                        MP_TAC))
                                                  [thenl_
                                                     (then_
                                                        (thenl_
                                                           (then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (thenl_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (then_
                                                                    (MATCH_MP_TAC
                                                                    num_WF)
                                                                    (X_GEN_TAC
                                                                    `m:num`))
                                                                    (DISCH_THEN
                                                                    (LABEL_TAC
                                                                    "*")))
                                                                    DISCH_TAC)
                                                                    (ASM_CASES_TAC
                                                                    `m = 0`))
                                                                    [
                                                                    then_
                                                                    (then_
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `f0:num->complex`;
                                                                    `h0:num->bool`])
                                                                    (ASM_REWRITE_TAC
                                                                    [LE_0]))
                                                                    (ASM
                                                                    SET_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (FIRST_ASSUM
                                                                    ((o)
                                                                    MP_TAC
                                                                    (C
                                                                    MATCH_MP
                                                                    (MATCH_MP
                                                                    (ARITH_RULE
                                                                    `~(m = 0) ==> m - 1 < m`)
                                                                    (ASSUME
                                                                    `~(m = 0)`))))))
                                                                    (ASM_SIMP_TAC
                                                                    [
                                                                    ARITH_RULE
                                                                    `x <= n ==> x - 1 <= n`;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    `f:num->complex`;
                                                                    `h:num->bool`]))
                                                                    STRIP_TAC)
                                                                    (ASM_CASES_TAC
                                                                    `m <= CARD(h:num->bool)`))
                                                                    [
                                                                    then_
                                                                    (MAP_EVERY
                                                                    EXISTS_TAC
                                                                    [
                                                                    `f:num->complex`;
                                                                    `h:num->bool`])
                                                                    (ASM_REWRITE_TAC
                                                                    []);
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ASSUME
                                                                    `h SUBSET {x | x < d /\ coprime (x,d)}`)))
                                                                    (DISCH_THEN
                                                                    ((o)
                                                                    MP_TAC
                                                                    (MATCH_MP
                                                                    (SET_RULE
                                                                    `s SUBSET t ==> ~(s = t) ==> ?a. a IN t /\ ~(a IN s)`)))))
                                                                    ANTS_TAC)
                                                                    [
                                                                    ASM_MESON_TAC
                                                                    [];
                                                                    REWRITE_TAC
                                                                    [IN_ELIM_THM]])
                                                                    (DISCH_THEN
                                                                    (X_CHOOSE_THEN
                                                                    `a:num`
                                                                    STRIP_ASSUME_TAC)))
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    `f:num->complex`;
                                                                    `h:num->bool`;
                                                                    `a:num`;
                                                                    `d:num`]
                                                                    CHARACTER_EXTEND_FROM_SUBGROUP)))
                                                                    (ASM_REWRITE_TAC
                                                                    [IN_DIFF;
                                                                    IN_ELIM_THM]))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `ff:num->complex`))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    `hh:num->bool`))
                                                                    STRIP_TAC)
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (REPEAT
                                                                    (thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])))
                                                                    (
                                                                    MATCH_MP_TAC
                                                                    LE_TRANS))
                                                                 (EXISTS_TAC
                                                                    `CARD((a:num) INSERT h)`))
                                                              (SUBGOAL_THEN
                                                                 `FINITE(h:num->bool)`
                                                                 ASSUME_TAC))
                                                           [then_
                                                              (then_
                                                                 (then_
                                                                    (
                                                                    MATCH_MP_TAC
                                                                    FINITE_SUBSET)
                                                                    (
                                                                    EXISTS_TAC
                                                                    `{x | x IN {x | x < d} /\ coprime(x,d)}`))
                                                                 (SIMP_TAC
                                                                    [FINITE_RESTRICT;
                                                                    FINITE_NUMSEG_LT]))
                                                              (ASM_REWRITE_TAC
                                                                 [IN_ELIM_THM]);
                                                           ALL_TAC]) CONJ_TAC)
                                                     [then_
                                                        (then_
                                                           (ASM_SIMP_TAC
                                                              [CARD_CLAUSES])
                                                           (UNDISCH_TAC
                                                              `m - 1 <= CARD(h:num->bool)`))
                                                        ARITH_TAC;
                                                     then_
                                                       (then_
                                                          (then_
                                                             (then_
                                                                (then_
                                                                   (MATCH_MP_TAC
                                                                    CARD_SUBSET)
                                                                   (ASM_REWRITE_TAC
                                                                    []))
                                                                (MATCH_MP_TAC
                                                                   FINITE_SUBSET))
                                                             (EXISTS_TAC
                                                                `{x | x IN {x | x < d} /\ coprime(x,d)}`))
                                                          (SIMP_TAC
                                                             [FINITE_RESTRICT;
                                                             FINITE_NUMSEG_LT]))
                                                       (ASM_REWRITE_TAC
                                                          [IN_ELIM_THM])];
                                                  ALL_TAC])
                                               (DISCH_THEN
                                                  ((o) MP_TAC
                                                     (SPEC
                                                        `CARD {x | x < d /\ coprime(x,d)}`))))
                                            (REWRITE_TAC [LE_REFL]))
                                         (REWRITE_TAC [LEFT_IMP_EXISTS_THM]))
                                      (MAP_EVERY X_GEN_TAC
                                         [`f:num->complex`;
                                         `h:num->bool`]))
                                   (ASM_CASES_TAC
                                      `h = {x | x < d /\ coprime (x,d)}`))
                                [ALL_TAC;
                                then_
                                  (then_
                                     (then_
                                        (then_
                                           (then_
                                              (then_
                                                 (then_
                                                    (then_
                                                       (then_
                                                          (DISCH_THEN
                                                             (CONJUNCTS_THEN2
                                                                ASSUME_TAC
                                                                MP_TAC))
                                                          (REWRITE_TAC
                                                             [CONJ_ASSOC]))
                                                       (MATCH_MP_TAC
                                                          (TAUT
                                                             `~b ==> a /\ b ==> c`)))
                                                    (REWRITE_TAC [NOT_LE]))
                                                 (MATCH_MP_TAC CARD_PSUBSET))
                                              (ASM_REWRITE_TAC [PSUBSET]))
                                           (MATCH_MP_TAC FINITE_SUBSET))
                                        (EXISTS_TAC
                                           `{x:num | x < d}`))
                                     (SIMP_TAC
                                        [FINITE_RESTRICT; FINITE_NUMSEG_LT]))
                                  (SET_TAC [])])
                             (FIRST_X_ASSUM SUBST_ALL_TAC))
                          (REWRITE_TAC [SUBSET; IN_ELIM_THM]))
                       (REWRITE_TAC [GSYM CONJ_ASSOC])) STRIP_TAC)
                 (EXISTS_TAC
                    `\n. if coprime(n,d) then f(n MOD d) else Cx(&0)`))
              (ASM_REWRITE_TAC [])) (REWRITE_TAC [dirichlet_character]))
        (REPEAT CONJ_TAC)) (X_GEN_TAC `x:num`))
  [then_
     (then_
        (then_
           (then_
              (then_
                 (REWRITE_TAC
                    [NUMBER_RULE
                       `coprime(x + d:num,d) <=> coprime(x,d)`])
                 COND_CASES_TAC) (ASM_REWRITE_TAC [])) AP_TERM_TAC)
        (ASM_SIMP_TAC [GSYM CONG; LE_1])) (CONV_TAC NUMBER_RULE);
  then_
    (then_ (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))
       (FIRST_X_ASSUM MATCH_MP_TAC))
    (ASM_SIMP_TAC [COPRIME_LMOD; DIVISION; LE_1]);
  thenl_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_ (X_GEN_TAC `y:num`)
                      (REWRITE_TAC [COPRIME_LMUL]))
                   (MAP_EVERY ASM_CASES_TAC
                      [`coprime(x,d)`; `coprime(y,d)`]))
                (ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]))
             (MATCH_MP_TAC EQ_TRANS))
          (EXISTS_TAC `f(((x MOD d) * (y MOD d)) MOD d):complex`))
       CONJ_TAC)
    [then_ AP_TERM_TAC (ASM_SIMP_TAC [MOD_MULT_MOD2; LE_1]);
    then_ (FIRST_X_ASSUM MATCH_MP_TAC)
      (ASM_SIMP_TAC [DIVISION; COPRIME_LMOD; LE_1])]];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence we get the full second orthogonality relation.                      *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_INEXPLICIT = Miz3_inline.prove
 (`!d n. vsum {c | dirichlet_character d c} (\c. c n) =
                if (n == 1) (mod d)
                then Cx(&(CARD {c | dirichlet_character d c}))
                else Cx(&0)`,
  ("@binding:100/dirichlet.ml:770:4:DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_INEXPLICIT:0", {miz|!d n. (vsum {c | dirichlet_character d c} (\c. c n) =
(if (n == 1) (mod d)
 then Cx (&(CARD {c | dirichlet_character d c}))
 else Cx (&0)))
proof
  let d n be num;
  cases;
  suppose d = 0 [case_hyp];
    chi_0 0 n + vec 0 = (if n = 1 then Cx (&(SUC 0)) else Cx (&0)) [sufficient2] by REWRITE_TAC [chi_0; COPRIME_0; VECTOR_ADD_RID; ARITH];
    vsum {chi_0 0} (\c. c n) =
    (if n = 1 then Cx (&(CARD {chi_0 0})) else Cx (&0)) [sufficient] by SIMP_TAC [VSUM_CLAUSES; CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY], case_hyp, sufficient2;
  qed by ASM_REWRITE_TAC
    [CONG_MOD_0;
    DIRICHLET_CHARACTER_0;
    SET_RULE `{x | x = a} = {a}`], case_hyp, sufficient;
  suppose ~(d = 0) [case_hyp2];
    cases;
    suppose d = 1 [case_hyp3];
      Cx (&1) + vec 0 = Cx (&(SUC 0)) [sufficient6] by REWRITE_TAC [VECTOR_ADD_RID; ARITH];
      vsum {(\n. Cx (&1))} (\c. c n) =
      Cx (&((CARD :((num->real^2)->bool)->num) {(\n. Cx (&1))})) [sufficient5] by SIMP_TAC [VSUM_CLAUSES; CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY], case_hyp2, case_hyp3, sufficient6;
      vsum {c | c = (\n. Cx (&1))} (\c. c n) =
      Cx (&((CARD :((num->real^2)->bool)->num) {c | c = (\n. Cx (&1))})) [sufficient4] by ASM_REWRITE_TAC [SET_RULE `{x | x = a} = {a}`], case_hyp2, case_hyp3, sufficient5;
      vsum {c | forall n. c n = Cx (&1)} (\c. c n) =
      Cx
      (&((CARD :((num->real^2)->bool)->num) {c | forall n. c n = Cx (&1)})) [sufficient3] by REWRITE_TAC [GSYM FUN_EQ_THM; ETA_AX], sufficient4;
    qed by ASM_REWRITE_TAC [CONG_MOD_1; DIRICHLET_CHARACTER_1], case_hyp2, case_hyp3, sufficient3;
    suppose ~(d = 1) [case_hyp4];
      cases;
      suppose (n == 1) (mod d) [case_hyp5];
        exists y.
            vsum {c | dirichlet_character d c} (\c. c n) = y /\
            y = Cx (&(CARD {c | dirichlet_character d c})) [sufficient7]
        proof
          take vsum {c | dirichlet_character d c} (\c. Cx (&1));
          thus vsum {c | dirichlet_character d c} (\c. c n) =
          vsum {c | dirichlet_character d c} (\c. Cx (&1))
          proof
            forall x.
                x IN {c | dirichlet_character d c}
                ==> (\c. c n) x = (\c. Cx (&1)) x [sufficient8] by (REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1; DIRICHLET_CHARACTER_CONG]), case_hyp2, case_hyp4, case_hyp5;
          qed by MATCH_MP_TAC VSUM_EQ, sufficient8;
          thus vsum {c | dirichlet_character d c} (\c. Cx (&1)) =
          Cx (&(CARD {c | dirichlet_character d c})) by (SIMP_TAC [FINITE_DIRICHLET_CHARACTERS; VSUM_CONST] THEN REWRITE_TAC [COMPLEX_CMUL; COMPLEX_MUL_RID]), case_hyp2, case_hyp4, case_hyp5;
        end;
        vsum {c | dirichlet_character d c} (\c. c n) =
        Cx (&(CARD {c | dirichlet_character d c})) [reduced] by MATCH_MP_TAC EQ_TRANS, sufficient7;
      qed by REWRITE_TAC, case_hyp5, reduced;
      suppose ~(n == 1) (mod d) [case_hyp6];
        vsum {c | dirichlet_character d c} (\x. x n) = Cx (&0) \/
        coprime (n,d) /\ (forall c. dirichlet_character d c ==> c n = Cx (&1))
        ==> vsum {c | dirichlet_character d c} (\c. c n) = Cx (&0) [sufficient9] by ASM_MESON_TAC
          [DIRICHLET_CHARACTER_DISCRIMINATOR;
          ARITH_RULE `~(d = 0) /\ ~(d = 1) ==> 1 < d`], case_hyp2, case_hyp4, case_hyp6;
        vsum {c | dirichlet_character d c} (\c. c n) = Cx (&0) [reduced2] by MP_TAC
          (SPECL [`d:num`; `n:num`]
             DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_WEAK), case_hyp2, case_hyp4, case_hyp6, sufficient9;
      qed by REWRITE_TAC, case_hyp6, reduced2;
    end;
  end;
end;
|miz}));;

let DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS = Miz3_inline.prove
 (`!d n. 1 <= d
         ==> vsum {c | dirichlet_character d c} (\c. c(n)) =
                if (n == 1) (mod d) then Cx(&(phi d)) else Cx(&0)`,
  ("@binding:100/dirichlet.ml:802:4:DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS:0", {miz|!d n.
    1 <= d
    ==> vsum {c | dirichlet_character d c} (\c. c n) =
        (if (n == 1) (num_mod d)
         then Cx (real_of_num (phi d))
         else Cx (real_of_num 0)) [1]
proof
  !n d.
      1 <= d
      ==> vsum {c | dirichlet_character d c} (\c. c n) =
          (if (n == 1) (num_mod d)
           then Cx (real_of_num (phi d))
           else Cx (real_of_num 0)) [2]
  proof
    let n d be num;
    assume 1 <= d [3];
    (n == 1) (num_mod d)
    ==> Cx (real_of_num (CARD {c | dirichlet_character d c})) =
    (if T then Cx (real_of_num (phi d)) else Cx (real_of_num 0)) [4]
    proof
      assume (n == 1) (num_mod d) [5];
      !k. ((1 <= k /\ k <= d) /\ (k == 1) (num_mod d)) = k = 1 [6]
      proof
        let k be num;
        d = 1 ==> (1 <= k /\ k <= d) /\ (k == 1) (num_mod d) ==> k = 1 [7]
        proof
          assume d = 1 [8];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [CONG_MOD_1; LE_ANTISYM]),3,5,8;
        ~(d = 1)
        ==> (1 <= k /\ k <= d) /\ (k == 1) (num_mod d)
        ==> k = 1 [9]
        proof
          assume ~(d = 1) [10];
          k = d
          ==> (1 <= k /\ k <= d) /\ (k == 1) (num_mod d)
          ==> k = 1 [11]
          proof
            assume k = d [12];
            ~(d <= d /\ num_divides d 1) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_ONE]),3,5,10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NUMBER_RULE (parse_term "(d == 1) (mod d) <=> d divides 1")]),3,5,10,12,13;
          ~(k = d)
          ==> (1 <= k /\ k <= d) /\ (k == 1) (num_mod d)
          ==> k = 1 [14]
          proof
            assume ~(k = d) [15];
            (k == 1) (num_mod d) ==> k <= d ==> 1 <= k ==> k = 1 [16]
            proof
              assume (k == 1) (num_mod d) [17];
              assume k <= d [18];
              assume 1 <= k [19];
              k < d /\ 1 < d /\ (k == 1) (num_mod d) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_LE]),3,5,10,15,19,18,17;
              ?n. k < n /\ 1 < n /\ (k == 1) (num_mod n) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d:num")),3,5,10,15,19,18,17,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_IMP_EQ),3,5,10,15,19,18,17,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,5,10,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:num = d")),3,5,10,11,14;
        (1 <= k /\ k <= d) /\ (k == 1) (num_mod d) ==> k = 1 [22]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d = 1")),3,5,7,9;
        k = 1 ==> (1 <= k /\ k <= d) /\ (k == 1) (num_mod d) [23]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE_REFL; CONG_REFL]),3,5;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),3,5,22,23;
      !x. ((1 <= x /\ x <= d) /\ (x == 1) (num_mod d)) = x = 1 [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "k:num")),3,5,6;
      {j | j IN 1..d /\ (j == 1) (num_mod d)} = {1} [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_SING; IN_ELIM_THM; IN_NUMSEG]),3,5,24;
      Cx (real_of_num (CARD {c | dirichlet_character d c})) =
      vsum {j | j IN 1..d /\ (j == 1) (num_mod d)}
      (\j. Cx (real_of_num (CARD {x | dirichlet_character d x}))) [26] by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "{j | j IN 1..d /\\ (j == 1) (mod d)} = {1}")
  (fun th -> SIMP_TAC [th; VSUM_SING])),3,5,25;
      Cx (real_of_num (CARD {c | dirichlet_character d c})) =
      vsum (1..d)
      (\j.
           if (j == 1) (num_mod d)
           then Cx (real_of_num (CARD {x | dirichlet_character d x}))
           else vec 0) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM VSUM_RESTRICT_SET; FINITE_NUMSEG]),3,5,26;
      Cx (real_of_num (phi d)) =
      vsum (1..d)
      (\j.
           if (j == 1) (num_mod d)
           then Cx (real_of_num (CARD {x | dirichlet_character d x}))
           else vec 0)
      ==> Cx (real_of_num (CARD {c | dirichlet_character d c})) =
          Cx (real_of_num (phi d)) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),3,5,27;
      (if chi_0 d IN {c | dirichlet_character d c}
       then Cx (real_of_num (phi d))
       else vec 0) =
      vsum (1..d)
      (\j.
           if (j == 1) (num_mod d)
           then Cx (real_of_num (CARD {x | dirichlet_character d x}))
           else vec 0)
      ==> Cx (real_of_num (CARD {c | dirichlet_character d c})) =
          Cx (real_of_num (phi d)) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; DIRICHLET_CHARACTER_CHI_0]),3,5,28;
      vsum {c | dirichlet_character d c}
      (\x.
           if x = chi_0 d
           then Cx (real_of_num (phi d))
           else Cx (real_of_num 0)) =
      vsum (1..d)
      (\j.
           if (j == 1) (num_mod d)
           then Cx (real_of_num (CARD {x | dirichlet_character d x}))
           else Cx (real_of_num 0))
      ==> Cx (real_of_num (CARD {c | dirichlet_character d c})) =
          Cx (real_of_num (phi d)) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VSUM_DELTA; GSYM COMPLEX_VEC_0]),3,5,29;
      (FINITE {c | dirichlet_character d c} /\ FINITE (1..d)
       ==> vsum {c | dirichlet_character d c}
           (\i. vsum (1..d) ((\c n. c n) i)) =
           vsum (1..d)
           (\j.
                vsum {c | dirichlet_character d c}
                (\i. (\c n. c n) i j)))
      ==> Cx (real_of_num (CARD {c | dirichlet_character d c})) =
          Cx (real_of_num (phi d)) [31] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_INEXPLICIT;
  DIRICHLET_CHARACTER_SUM_OVER_NUMBERS;
  FINITE_NUMSEG;
  FINITE_DIRICHLET_CHARACTERS;
  ETA_AX])),3,5,30;
      Cx (real_of_num (CARD {c | dirichlet_character d c})) =
      Cx (real_of_num (phi d)) [32] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\c n. (c:num->complex) n";
     parse_term "{c | dirichlet_character d c}";
     parse_term "1..d"] VSUM_SWAP)),3,5,31;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,32;
    ~(n == 1) (num_mod d)
    ==> Cx (real_of_num 0) =
    (if F then Cx (real_of_num (phi d)) else Cx (real_of_num 0)) [33]
    proof
      assume ~(n == 1) (num_mod d) [34];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,34;
    (if (n == 1) (num_mod d)
     then Cx (real_of_num (CARD {c | dirichlet_character d c}))
     else Cx (real_of_num 0)) =
    (if (n == 1) (num_mod d)
     then Cx (real_of_num (phi d))
     else Cx (real_of_num 0)) [35]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,33;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_INEXPLICIT]),3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* L-series, just at the point s = 1.                                        *)
(* ------------------------------------------------------------------------- *)

let Lfunction_DEF = new_definition
 `Lfunction c = infsum (from 1) (\n. c(n) / Cx(&n))`;;

let BOUNDED_LFUNCTION_PARTIAL_SUMS = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> bounded {vsum (1..n) c | n IN (:num)}`,
  ("@binding:100/dirichlet.ml:836:4:BOUNDED_LFUNCTION_PARTIAL_SUMS:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> bounded {vsum (1..n) c | n IN (:num)})
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  exists t. bounded t /\ {vsum (1..n MOD d) c | n IN (:num)} SUBSET t [sufficient2]
  proof
    take IMAGE (\n. vsum (1..n) c) (0..d);
    now [sufficient5]
      let n be num;
      thus n IN (:num) ==> vsum (1..n MOD d) c IN IMAGE (\n. vsum (1..n) c) (0..d)
      proof
        exists x. vsum (1..n MOD d) c = vsum (1..x) c /\ x IN 0..d [sufficient6]
        proof
          take n MOD d;
        qed by (REWRITE_TAC [IN_NUMSEG; LE_0] THEN ASM_MESON_TAC
          [LT_IMP_LE; DIVISION; DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]), hyp;
      qed by REWRITE_TAC [IN_UNIV; IN_IMAGE], sufficient6;
    end;
    forall x.
        x IN (:num)
        ==> vsum (1..x MOD d) c IN IMAGE (\n. vsum (1..n) c) (0..d) [sufficient4] by X_GEN_TAC `n:num`, hyp, sufficient5;
    {vsum (1..n MOD d) c | n IN (:num)} SUBSET
    IMAGE (\n. vsum (1..n) c) (0..d) [sufficient3] by REWRITE_TAC [SIMPLE_IMAGE; SUBSET; FORALL_IN_IMAGE], sufficient4;
  qed by SIMP_TAC [FINITE_IMP_BOUNDED; FINITE_IMAGE; FINITE_NUMSEG], hyp, sufficient3;
  bounded {vsum (1..n MOD d) c | n IN (:num)} [sufficient] by MATCH_MP_TAC BOUNDED_SUBSET, sufficient2;
qed by FIRST_ASSUM
  (fun th -> ONCE_REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_SUM_MOD th]), hyp, sufficient;
|miz}));;

let LFUNCTION = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ((\n. c(n) / Cx(&n)) sums (Lfunction c)) (from 1)`,
  ("@binding:100/dirichlet.ml:851:4:LFUNCTION:0", {miz|!d c. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((dirichlet_character :num->(num->real^2)->bool) (d :num))
     (c :num->real^2)))
   (((~) :bool->bool)
    ((((=) :(num->real^2)->(num->real^2)->bool) (c :num->real^2))
     ((chi_0 :num->num->real^2) (d :num))))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(n :num).
     (((complex_div :real^2->real^2->real^2)
       ((c :num->real^2) (n :num)))
      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))
   ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
  ((from :num->num->bool)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  (forall n. real (inv (Cx (&n)))) /\
  (forall n. 1 <= n ==> Re (inv (Cx (&(n + 1)))) <= Re (inv (Cx (&n)))) /\
  ((\n. inv (Cx (&n))) --> Cx (&0)) sequentially [sufficient5] by (REWRITE_TAC [LIM_INV_N; GSYM CX_INV; REAL_CX; RE_CX] THEN SIMP_TAC [REAL_LE_INV2; REAL_OF_NUM_LE; REAL_OF_NUM_LT; LE_1; LE_ADD]), hyp;
  bounded {vsum (1..n) c | n IN (:num)} /\
  (forall n. real (inv (Cx (&n)))) /\
  (forall n. 1 <= n ==> Re (inv (Cx (&(n + 1)))) <= Re (inv (Cx (&n)))) /\
  ((\n. inv (Cx (&n))) --> Cx (&0)) sequentially [sufficient4] by FIRST_ASSUM
    (fun th -> REWRITE_TAC [MATCH_MP BOUNDED_LFUNCTION_PARTIAL_SUMS th]), hyp, sufficient5;
  exists N m.
      bounded {vsum (m..n) c | n IN (:num)} /\
      (forall n. real (inv (Cx (&n)))) /\
      (forall n.
           N <= n ==> Re (inv (Cx (&(n + 1)))) <= Re (inv (Cx (&n)))) /\
      ((\n. inv (Cx (&n))) --> Cx (&0)) sequentially [sufficient3] by REPEAT (EXISTS_TAC `1`), hyp, sufficient4;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   (\(n :num).
    (((complex_mul :real^2->real^2->real^2) ((c :num->real^2) (n :num)))
     ((complex_inv :real^2->real^2)
      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))) [sufficient2] by MATCH_MP_TAC SERIES_DIRICHLET_COMPLEX, sufficient3;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   (\(n :num).
    (((complex_div :real^2->real^2->real^2) ((c :num->real^2) (n :num)))
     ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))) [sufficient] by REWRITE_TAC [complex_div], sufficient2;
qed by SIMP_TAC [Lfunction_DEF; SUMS_INFSUM], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Other properties of conjugate characters.                                 *)
(* ------------------------------------------------------------------------- *)

let CNJ_CHI_0 = Miz3_inline.prove
 (`!d n. cnj(chi_0 d n) = chi_0 d n`,
  ("@binding:100/dirichlet.ml:865:4:CNJ_CHI_0:0", {miz|forall d n. cnj (chi_0 d n) = chi_0 d n
proof
  let d n be num;
  cnj (if coprime (n,d) then Cx (&1) else Cx (&0)) =
  (if coprime (n,d) then Cx (&1) else Cx (&0)) [sufficient]
  proof
    cases;
    suppose coprime (n,d) [case_hyp];
    qed by ASM_REWRITE_TAC [CNJ_CX], case_hyp;
    suppose ~coprime (n,d) [case_hyp2];
    qed by ASM_REWRITE_TAC [CNJ_CX], case_hyp2;
  end;
qed by REWRITE_TAC [chi_0], sufficient;
|miz}));;

let LFUNCTION_CNJ = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> Lfunction (\n. cnj(c n)) = cnj(Lfunction c)`,
  ("@binding:100/dirichlet.ml:870:4:LFUNCTION_CNJ:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> Lfunction (\n. cnj (c n)) = cnj (Lfunction c)
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(n :num).
      ((cnj :real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         ((c :num->real^2) (n :num)))
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))
    ((cnj :real^2->real^2)
     (((infsum :(num->bool)->(num->real^2)->real^2)
       ((from :num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      (\(n :num).
       (((complex_div :real^2->real^2->real^2)
         ((c :num->real^2) (n :num)))
        ((cnj :real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))))
   ((from :num->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [sufficient4] by (REWRITE_TAC [SUMS_CNJ; CNJ_CX; GSYM Lfunction_DEF] THEN ASM_MESON_TAC [LFUNCTION]), hyp;
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(n :num).
      (((complex_div :real^2->real^2->real^2)
        ((cnj :real^2->real^2) ((c :num->real^2) (n :num))))
       ((cnj :real^2->real^2)
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))
    ((cnj :real^2->real^2)
     (((infsum :(num->bool)->(num->real^2)->real^2)
       ((from :num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      (\(n :num).
       (((complex_div :real^2->real^2->real^2)
         ((c :num->real^2) (n :num)))
        ((cnj :real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))))
   ((from :num->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [sufficient3] by REWRITE_TAC [GSYM CNJ_DIV], sufficient4;
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(n :num).
      (((complex_div :real^2->real^2->real^2)
        ((cnj :real^2->real^2) ((c :num->real^2) (n :num))))
       ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))
    ((cnj :real^2->real^2)
     (((infsum :(num->bool)->(num->real^2)->real^2)
       ((from :num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      (\(n :num).
       (((complex_div :real^2->real^2->real^2)
         ((c :num->real^2) (n :num)))
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
   ((from :num->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [sufficient2] by ONCE_REWRITE_TAC [GSYM CNJ_CX], sufficient3;
  ((((=) :real^2->real^2->bool)
    (((infsum :(num->bool)->(num->real^2)->real^2)
      ((from :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (\(n :num).
      (((complex_div :real^2->real^2->real^2)
        ((cnj :real^2->real^2) ((c :num->real^2) (n :num))))
       ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))
   ((cnj :real^2->real^2)
    (((infsum :(num->bool)->(num->real^2)->real^2)
      ((from :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (\(n :num).
      (((complex_div :real^2->real^2->real^2)
        ((c :num->real^2) (n :num)))
       ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))) [sufficient] by MATCH_MP_TAC INFSUM_UNIQUE, sufficient2;
qed by REWRITE_TAC [Lfunction_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Explicit bound on truncating the Lseries.                                 *)
(* ------------------------------------------------------------------------- *)

let LFUNCTION_PARTIAL_SUM = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ?B. &0 < B /\
                 !n. 1 <= n
                     ==> norm(Lfunction c - vsum(1..n) (\n. c(n) / Cx(&n)))
                          <= B / (&n + &1)`,
  ("@binding:100/dirichlet.ml:884:4:LFUNCTION_PARTIAL_SUM:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> (exists B.
         &0 < B /\
         (forall n.
              1 <= n
              ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                  B / (&n + &1))))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  forall B.
      &0 < B /\
      (forall m n.
           1 <= m ==> norm (vsum (m..n) (\k. c k / Cx (&k))) <= B / &m)
      ==> &0 < B /\
          (forall n.
               1 <= n
               ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                   B / (&n + &1)) [sufficient9]
  proof
    let B be real;
    assume &0 < B /\
    (forall m n.
         1 <= m ==> norm (vsum (m..n) (\k. c k / Cx (&k))) <= B / &m) [hyp2];
    now [sufficient11]
      let k be num;
      thus 1 <= k
      ==> norm (Lfunction c - vsum (1..k) (\n. c n / Cx (&n))) <=
          B / (&k + &1)
      proof
        assume 1 <= k [hyp3];
        exists f.
            ~trivial_limit sequentially /\
            (f --> Lfunction c - vsum (1..k) (\n. c n / Cx (&n))) sequentially /\
            eventually (\x. norm (f x) <= B / (&k + &1)) sequentially [sufficient12]
        proof
          take \n. vsum (k + 1..n) (\n. c n / Cx (&n));
          ((\n. vsum (k + 1..n) (\n. c n / Cx (&n))) -->
           Lfunction c - vsum (1..k) (\n. c n / Cx (&n)))
          sequentially /\
          eventually
          (\x. norm (vsum (k + 1..x) (\n. c n / Cx (&n))) <= B / (&k + &1))
          sequentially [sufficient13]
          proof
            thus ((\n. vsum (k + 1..n) (\n. c n / Cx (&n))) -->
             Lfunction c - vsum (1..k) (\n. c n / Cx (&n)))
            sequentially
            proof
              (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
                 (\(n :num).
                  (((complex_div :real^2->real^2->real^2)
                    ((c :num->real^2) (n :num)))
                   ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))
                ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
               ((from :num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [fact] by MATCH_MP LFUNCTION, hyp;
              exists N.
                  forall n.
                      N <= n
                      ==> vsum (1..n) (\n. c n / Cx (&n)) -
                          vsum (1..k) (\n. c n / Cx (&n)) -
                          vsum (k + 1..n) (\n. c n / Cx (&n)) =
                          vec 0 [sufficient22]
              proof
                take k + 1;
                now [sufficient23]
                  let m be num;
                  thus k + 1 <= m
                  ==> vsum (1..m) (\n. c n / Cx (&n)) -
                      vsum (1..k) (\n. c n / Cx (&n)) -
                      vsum (k + 1..m) (\n. c n / Cx (&n)) =
                      vec 0
                  proof
                    assume k + 1 <= m [hyp4];
                    k <= m [fact2] by MATCH_MP (ARITH_RULE `k + 1 <= m ==> k <= m`), hyp4;
                    now [sufficient27]
                      let d' be num;
                      assume m = k + d' [hyp5];
                      thus (vsum (1..k) (\n. c n / Cx (&n)) +
                       vsum (k + 1..k + d') (\n. c n / Cx (&n))) -
                      vsum (1..k) (\n. c n / Cx (&n)) -
                      vsum (k + 1..k + d') (\n. c n / Cx (&n)) =
                      vec 0 by VECTOR_ARITH_TAC, hyp, hyp2, hyp3, hyp4, hyp5;
                    end;
                    forall d.
                        m = k + d
                        ==> (vsum (1..k) (\n. c n / Cx (&n)) +
                             vsum (k + 1..k + d) (\n. c n / Cx (&n))) -
                            vsum (1..k) (\n. c n / Cx (&n)) -
                            vsum (k + 1..k + d) (\n. c n / Cx (&n)) =
                            vec 0 [sufficient26] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, sufficient27;
                    forall d.
                        m = k + d
                        ==> vsum (1..k + d) (\n. c n / Cx (&n)) -
                            vsum (1..k) (\n. c n / Cx (&n)) -
                            vsum (k + 1..k + d) (\n. c n / Cx (&n)) =
                            vec 0 [sufficient25] by ASM_SIMP_TAC
                      [VSUM_ADD_SPLIT; ARITH_RULE `1 <= k ==> 1 <= k + 1`], hyp, hyp2, hyp3, hyp4, sufficient26;
                    k <= m
                    ==> vsum (1..m) (\n. c n / Cx (&n)) -
                        vsum (1..k) (\n. c n / Cx (&n)) -
                        vsum (k + 1..m) (\n. c n / Cx (&n)) =
                        vec 0 [sufficient24] by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM], hyp, hyp2, hyp3, hyp4, sufficient25;
                  qed by MATCH_MP_TAC, sufficient24, fact2;
                end;
              qed by X_GEN_TAC `m:num`, hyp, hyp2, hyp3, sufficient23;
              eventually
              (\x.
                   (\x.
                        vsum (1..x) (\n. c n / Cx (&n)) -
                        vsum (1..k) (\n. c n / Cx (&n)) -
                        vsum (k + 1..x) (\n. c n / Cx (&n)))
                   x =
                   vec 0)
              sequentially [sufficient21] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient22;
              ((\x.
                    vsum (1..x) (\n. c n / Cx (&n)) -
                    vsum (1..k) (\n. c n / Cx (&n)) -
                    vsum (k + 1..x) (\n. c n / Cx (&n))) -->
               vec 0)
              sequentially [sufficient20] by MATCH_MP_TAC LIM_EVENTUALLY, sufficient21;
              ((\x.
                    (\x.
                         (\n. vsum (1..n) (\n. c n / Cx (&n))) x -
                         (\x. vsum (1..k) (\n. c n / Cx (&n))) x)
                    x -
                    (\n. vsum (k + 1..n) (\n. c n / Cx (&n))) x) -->
               vec 0)
              sequentially [sufficient19] by REWRITE_TAC [], sufficient20;
              ((\x.
                    (\n. vsum (1..n) (\n. c n / Cx (&n))) x -
                    (\x. vsum (1..k) (\n. c n / Cx (&n))) x) -->
               Lfunction c - vsum (1..k) (\n. c n / Cx (&n)))
              sequentially
              ==> ((\n. vsum (k + 1..n) (\n. c n / Cx (&n))) -->
                   Lfunction c - vsum (1..k) (\n. c n / Cx (&n)))
                  sequentially [sufficient18] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM), sufficient19;
              ((\n. vsum (1..n) (\n. c n / Cx (&n))) --> Lfunction c) sequentially /\
              ((\x. vsum (1..k) (\n. c n / Cx (&n))) -->
               vsum (1..k) (\n. c n / Cx (&n)))
              sequentially
              ==> ((\n. vsum (k + 1..n) (\n. c n / Cx (&n))) -->
                   Lfunction c - vsum (1..k) (\n. c n / Cx (&n)))
                  sequentially [sufficient17] by DISCH_THEN ((o) MP_TAC (MATCH_MP LIM_SUB)), hyp, hyp2, hyp3, sufficient18;
              ((((==>) :bool->bool->bool)
                (((((-->) :(num->real^2)->real^2->(num)net->bool)
                   (\(x :num).
                    (((vsum :(num->bool)->(num->real^2)->real^2)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
                     (\(n :num).
                      (((complex_div :real^2->real^2->real^2)
                        ((c :num->real^2) (n :num)))
                       ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
                  (((vsum :(num->bool)->(num->real^2)->real^2)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
                   (\(n :num).
                    (((complex_div :real^2->real^2->real^2)
                      ((c :num->real^2) (n :num)))
                     ((Cx :real->real^2) ((real_of_num :num->real) (n :num)))))))
                 (sequentially :(num)net)))
               ((((==>) :bool->bool->bool)
                 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
                    (\(n :num).
                     (((complex_div :real^2->real^2->real^2)
                       ((c :num->real^2) (n :num)))
                      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))
                   ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
                  ((from :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((((-->) :(num->real^2)->real^2->(num)net->bool)
                   (\(n :num).
                    (((vsum :(num->bool)->(num->real^2)->real^2)
                      ((((..) :num->num->num->bool)
                        ((((+) :num->num->num) (k :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                       (n :num)))
                     (\(n :num).
                      (((complex_div :real^2->real^2->real^2)
                        ((c :num->real^2) (n :num)))
                       ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
                  (((vector_sub :real^2->real^2->real^2)
                    ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
                   (((vsum :(num->bool)->(num->real^2)->real^2)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
                    (\(n :num).
                     (((complex_div :real^2->real^2->real^2)
                       ((c :num->real^2) (n :num)))
                      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
                 (sequentially :(num)net)))) [sufficient16] by REWRITE_TAC [GSYM IMP_CONJ_ALT; sums; FROM_INTER_NUMSEG], sufficient17;
              ((((==>) :bool->bool->bool)
                (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
                   (\(n :num).
                    (((complex_div :real^2->real^2->real^2)
                      ((c :num->real^2) (n :num)))
                     ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))
                  ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
                 ((from :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((((-->) :(num->real^2)->real^2->(num)net->bool)
                  (\(n :num).
                   (((vsum :(num->bool)->(num->real^2)->real^2)
                     ((((..) :num->num->num->bool)
                       ((((+) :num->num->num) (k :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (n :num)))
                    (\(n :num).
                     (((complex_div :real^2->real^2->real^2)
                       ((c :num->real^2) (n :num)))
                      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
                 (((vector_sub :real^2->real^2->real^2)
                   ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
                  (((vsum :(num->bool)->(num->real^2)->real^2)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
                   (\(n :num).
                    (((complex_div :real^2->real^2->real^2)
                      ((c :num->real^2) (n :num)))
                     ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))))))
                (sequentially :(num)net))) [sufficient15] by MP_TAC
                (ISPECL
                   [`sequentially`;
                   `vsum (1..k) (\n. c n / Cx (&n))`] LIM_CONST), hyp, hyp2, hyp3, sufficient16;
            qed by MATCH_MP_TAC, sufficient15, fact;
            thus eventually
            (\x. norm (vsum (k + 1..x) (\n. c n / Cx (&n))) <= B / (&k + &1))
            sequentially
            proof
              forall x.
                  (\x. norm (vsum (k + 1..x) (\n. c n / Cx (&n))) <= B / (&k + &1)) x [sufficient14] by ASM_SIMP_TAC [ARITH_RULE `1 <= k + 1`; REAL_OF_NUM_ADD], hyp2;
            qed by MATCH_MP_TAC ALWAYS_EVENTUALLY, sufficient14;
          end;
        qed by REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], sufficient13;
      qed by MATCH_MP_TAC (ISPEC `sequentially` LIM_NORM_UBOUND), sufficient12;
    end;
    forall n.
        1 <= n
        ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
            B / (&n + &1) [sufficient10] by X_GEN_TAC `k:num`, hyp, hyp2, sufficient11;
  qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient10;
  (exists B.
       &0 < B /\
       (forall m n.
            1 <= m ==> norm (vsum (m..n) (\k. c k / Cx (&k))) <= B / &m))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient8] by MATCH_MP_TAC MONO_EXISTS, sufficient9;
  (exists B.
       &0 < B /\
       (forall m n.
            1 <= m
            ==> norm (vsum (m..n) (\k. c k * Cx (inv (&k)))) <=
                B * inv (&m)))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient7] by REWRITE_TAC [CX_INV; GSYM complex_div; GSYM real_div], sufficient8;
  (exists B.
       &0 < B /\
       (forall m n.
            1 <= m
            ==> norm (vsum (m..n) (\k. c k * Cx (inv (&k)))) <=
                B * norm (Cx (inv (&m)))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient6] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NUM], sufficient7;
  ((forall n. 1 <= n ==> &0 <= inv (&n))
   ==> (exists B.
            &0 < B /\
            (forall m n.
                 1 <= m
                 ==> norm (vsum (m..n) (\k. c k * Cx (inv (&k)))) <=
                     B * norm (Cx (inv (&m))))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient5] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS], sufficient6;
  ((forall n. 1 <= n ==> &0 <= inv (&n)) /\
   (forall n. 1 <= n ==> inv (&(n + 1)) <= inv (&n))
   ==> (exists B.
            &0 < B /\
            (forall m n.
                 1 <= m
                 ==> norm (vsum (m..n) (\k. c k * Cx (inv (&k)))) <=
                     B * norm (Cx (inv (&m))))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient4] by SIMP_TAC [REAL_LE_INV2; REAL_OF_NUM_LE; REAL_OF_NUM_LT; LE_1; LE_ADD], hyp, sufficient5;
  ((forall n.
        1 <= n ==> real (inv (Cx (&n))) /\ &0 <= Re (inv (Cx (&n)))) /\
   (forall n. 1 <= n ==> Re (inv (Cx (&(n + 1)))) <= Re (inv (Cx (&n))))
   ==> (exists B.
            &0 < B /\
            (forall m n.
                 1 <= m
                 ==> norm (vsum (m..n) (\k. c k * inv (Cx (&k)))) <=
                     B * norm (inv (Cx (&m))))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient3] by REWRITE_TAC [LIM_INV_N; GSYM CX_INV; REAL_CX; RE_CX], sufficient4;
  (bounded {vsum (1..n) c | n IN (:num)} /\
   (forall n.
        1 <= n ==> real (inv (Cx (&n))) /\ &0 <= Re (inv (Cx (&n)))) /\
   (forall n. 1 <= n ==> Re (inv (Cx (&(n + 1)))) <= Re (inv (Cx (&n))))
   ==> (exists B.
            &0 < B /\
            (forall m n.
                 1 <= m
                 ==> norm (vsum (m..n) (\k. c k * inv (Cx (&k)))) <=
                     B * norm (inv (Cx (&m))))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient2] by FIRST_ASSUM
    (fun th -> REWRITE_TAC [MATCH_MP BOUNDED_LFUNCTION_PARTIAL_SUMS th]), hyp, sufficient3;
  (1 <= 1 /\
   bounded {vsum (1..n) c | n IN (:num)} /\
   (forall n.
        1 <= n
        ==> real ((\n. inv (Cx (&n))) n) /\
            &0 <= Re ((\n. inv (Cx (&n))) n)) /\
   (forall n.
        1 <= n
        ==> Re ((\n. inv (Cx (&n))) (n + 1)) <=
            Re ((\n. inv (Cx (&n))) n))
   ==> (exists B.
            &0 < B /\
            (forall m n.
                 1 <= m
                 ==> norm (vsum (m..n) (\k. c k * (\n. inv (Cx (&n))) k)) <=
                     B * norm ((\n. inv (Cx (&n))) m))))
  ==> (exists B.
           &0 < B /\
           (forall n.
                1 <= n
                ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                    B / (&n + &1))) [sufficient] by REWRITE_TAC [LE_REFL], sufficient2;
qed by MP_TAC
  (ISPECL
     [`c:num->complex`;
     `\n. inv(Cx(&n))`;
     `1`;
     `1`] SERIES_DIRICHLET_COMPLEX_EXPLICIT), hyp, sufficient;
|miz}));;

let LFUNCTION_PARTIAL_SUM_STRONG = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ?B. &0 < B /\
                 !n. norm(Lfunction c - vsum(1..n) (\n. c(n) / Cx(&n)))
                         <= B / (&n + &1)`,
  ("@binding:100/dirichlet.ml:921:4:LFUNCTION_PARTIAL_SUM_STRONG:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> (exists B.
         &0 < B /\
         (forall n.
              norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
              B / (&n + &1))))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  exists B.
      &0 < B /\
      (forall n.
           1 <= n
           ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
               B / (&n + &1)) [fact] by MATCH_MP LFUNCTION_PARTIAL_SUM, hyp;
  now [sufficient2]
    let B be real;
    assume &0 < B [hyp2];
    assume forall n.
        1 <= n
        ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
            B / (&n + &1) [hyp3];
    thus exists B.
        &0 < B /\
        (forall n.
             norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
             B / (&n + &1))
    proof
      take max B (norm (Lfunction c));
      forall n.
          norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
          max B (norm (Lfunction c)) / (&n + &1) [sufficient3]
      proof
        let n be num;
        cases;
        suppose n = 0 [case_hyp];
        qed by (ASM_REWRITE_TAC [VSUM_CLAUSES_NUMSEG; VECTOR_SUB_RZERO; ARITH] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp;
        suppose ~(n = 0) [case_hyp2];
          1 <= n
          ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
              B / (&n + &1) [fact2] by SPEC `n:num`, hyp3;
          B / (&n + &1) <= max B (norm (Lfunction c)) / (&n + &1) [sufficient6] by (ASM_SIMP_TAC [REAL_LE_DIV2_EQ; REAL_ARITH `&0 < &n + &1`] THEN REAL_ARITH_TAC), hyp, hyp2, case_hyp2;
          norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <= B / (&n + &1)
          ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
              max B (norm (Lfunction c)) / (&n + &1) [sufficient5] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient6;
          (1 <= n
           ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
               B / (&n + &1))
          ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
              max B (norm (Lfunction c)) / (&n + &1) [sufficient4] by ASM_SIMP_TAC [LE_1], hyp, hyp2, case_hyp2, sufficient5;
        qed by MATCH_MP_TAC, sufficient4, fact2;
      end;
    qed by ASM_SIMP_TAC [REAL_LT_MAX], hyp, hyp2, hyp3, sufficient3;
  end;
  (exists B.
       &0 < B /\
       (forall n.
            1 <= n
            ==> norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                B / (&n + &1)))
  ==> (exists B.
           &0 < B /\
           (forall n.
                norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                B / (&n + &1))) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First key bound, when the Lfunction is not zero (as indeed it isn't).     *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT_LEMMA = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> bounded
              { Lfunction(c) *
                vsum(1..x) (\n. c(n) * Cx(mangoldt n / &n)) -
                vsum(1..x) (\n. c(n) * Cx(log(&n) / &n)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:943:4:BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT_LEMMA:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> bounded
    {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
     vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)})
proof
  forall d c.
      dirichlet_character d c /\ ~(c = chi_0 d)
      ==> (exists b.
               &0 < b /\
               (forall x.
                    norm
                    (Lfunction c *
                     vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                     vsum (1..x) (\n. c n * Cx (log (&n) / &n))) <=
                    b)) [sufficient]
  proof
    let d be num;
    let c be num->real^2;
    assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
    dirichlet_character d c [part] by MESON_TAC, hyp;
    ~(c = chi_0 d) [part2] by MESON_TAC, hyp;
    now [sufficient13]
      let B be real;
      assume &0 < B [hyp2];
      assume forall n.
          norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
          B / (&n + &1) [hyp3];
      thus exists b.
          &0 < b /\
          (forall x.
               norm
               (vsum (1..x)
               (\x'.
                    (Lfunction c -
                     vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                    c x' *
                    Cx (mangoldt x') *
                    inv (Cx (&x')))) <=
               b)
      proof
        take &18 * B;
        forall x.
            norm
            (vsum (1..x)
            (\x'.
                 (Lfunction c - vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                 c x' *
                 Cx (mangoldt x') *
                 inv (Cx (&x')))) <=
            &18 * B [sufficient14]
        proof
          let x be num;
          sum (1..x)
          (\a.
               (norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                norm (c a)) *
               mangoldt a / &a) <=
          &18 * B [sufficient20]
          proof
            cases;
            suppose x = 0 [case_hyp];
            qed by ASM_SIMP_TAC
              [SUM_CLAUSES_NUMSEG;
              ARITH;
              REAL_LE_MUL;
              REAL_LT_IMP_LE;
              REAL_OF_NUM_LT;
              ARITH], hyp2, case_hyp;
            suppose ~(x = 0) [case_hyp2];
              exists y.
                  sum (1..x)
                  (\a.
                       (norm
                        (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                        norm (c a)) *
                       mangoldt a / &a) <=
                  y /\
                  y <= &18 * B [sufficient21]
              proof
                take sum (1..x) (\n. B / &x * mangoldt n);
                thus sum (1..x)
                (\a.
                     (norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                      norm (c a)) *
                     mangoldt a / &a) <=
                sum (1..x) (\n. B / &x * mangoldt n)
                proof
                  now [sufficient26]
                    let n be num;
                    thus 1 <= n /\ n <= x
                    ==> (\a.
                             (norm
                              (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                              norm (c a)) *
                             mangoldt a / &a)
                        n <=
                        (\n. B / &x * mangoldt n) n
                    proof
                      assume 1 <= n /\ n <= x [hyp4];
                      1 <= n [part3] by MESON_TAC, hyp4;
                      n <= x [part4] by MESON_TAC, hyp4;
                      (norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                       (if coprime (d,n) then &1 else &0)) *
                      mangoldt n / &n <=
                      B / &x * mangoldt n [sufficient28]
                      proof
                        cases;
                        suppose coprime (d,n) [case_hyp3];
                          exists y.
                              norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) <=
                              y /\
                              y <= B / &x * &n [sufficient34]
                          proof
                            take B / (&(x DIV n) + &1);
                            1 <= x [fact] by ASM_ARITH_TAC, part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3;
                            x <= (x DIV n + 1) * n [sufficient43] by (MP_TAC (SPECL [`x:num`; `n:num`] DIVISION) THEN ASM_ARITH_TAC), part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, fact;
                            &x <= (&(x DIV n) + &1) * &n [sufficient42] by REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE], sufficient43;
                            &x / &n <= &(x DIV n) + &1 [sufficient41] by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, fact, sufficient42;
                            &0 < &x * inv (&n) /\ &x * inv (&n) <= &(x DIV n) + &1 [sufficient40] by ASM_SIMP_TAC [GSYM real_div; REAL_LT_DIV; REAL_OF_NUM_LT; LE_1], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, fact, sufficient41;
                            inv (&(x DIV n) + &1) <= inv (&x * inv (&n)) [sufficient39] by MATCH_MP_TAC REAL_LE_INV2, sufficient40;
                            inv (&(x DIV n) + &1) <= inv (&x) * inv (inv (&n)) [sufficient38] by ONCE_REWRITE_TAC [GSYM REAL_INV_MUL], sufficient39;
                            inv (&(x DIV n) + &1) <= inv (&x) * &n [sufficient37] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_INV_INV], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, sufficient38;
                            B * inv (&(x DIV n) + &1) <= B * inv (&x) * &n [sufficient36] by ASM_SIMP_TAC [REAL_LE_LMUL_EQ], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, sufficient37;
                            B / (&(x DIV n) + &1) <= B / &x * &n [sufficient35] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient36;
                          qed by ASM_REWRITE_TAC [GSYM complex_div], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, sufficient35;
                          norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) <=
                          B / &x * &n [sufficient33] by MATCH_MP_TAC REAL_LE_TRANS, sufficient34;
                          norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                          inv (&n) <=
                          B * inv (&x) [sufficient32] by ASM_SIMP_TAC [GSYM real_div; REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, sufficient33;
                          norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                          inv (&n) <=
                          B * inv (&x) /\
                          &0 <= mangoldt n [sufficient31] by REWRITE_TAC [MANGOLDT_POS_LE], sufficient32;
                          (norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                           inv (&n)) *
                          mangoldt n <=
                          (B * inv (&x)) * mangoldt n [sufficient30] by MATCH_MP_TAC REAL_LE_RMUL, sufficient31;
                          norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                          mangoldt n / &n <=
                          B / &x * mangoldt n [sufficient29] by REWRITE_TAC
                            [real_div; REAL_ARITH `a * b * c <= d <=> (a * c) * b <= d`], sufficient30;
                          (norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) * &1) *
                          mangoldt n / &n <=
                          B / &x * mangoldt n [reduced] by ASM_SIMP_TAC
                            [REAL_MUL_LZERO;
                            REAL_MUL_RZERO;
                            REAL_MUL_RID;
                            REAL_LE_MUL;
                            REAL_LE_DIV;
                            REAL_POS;
                            REAL_LT_IMP_LE;
                            MANGOLDT_POS_LE], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp3, sufficient29;
                        qed by REWRITE_TAC, case_hyp3, reduced;
                        suppose ~coprime (d,n) [case_hyp4];
                        qed by ASM_SIMP_TAC
                          [REAL_MUL_LZERO;
                          REAL_MUL_RZERO;
                          REAL_MUL_RID;
                          REAL_LE_MUL;
                          REAL_LE_DIV;
                          REAL_POS;
                          REAL_LT_IMP_LE;
                          MANGOLDT_POS_LE], part, part2, hyp2, hyp3, case_hyp2, part3, part4, case_hyp4;
                      end;
                      (norm (Lfunction c - vsum (1..x DIV n) (\k. c k * inv (Cx (&k)))) *
                       norm (c n)) *
                      mangoldt n / &n <=
                      B / &x * mangoldt n [sufficient27] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM th]), part, part2, hyp2, hyp3, case_hyp2, part3, part4, sufficient28;
                    qed by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, case_hyp2, part3, part4, sufficient27;
                  end;
                  forall i.
                      1 <= i /\ i <= x
                      ==> (\a.
                               (norm
                                (Lfunction c -
                                 vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                                norm (c a)) *
                               mangoldt a / &a)
                          i <=
                          (\n. B / &x * mangoldt n) i [sufficient25] by X_GEN_TAC `n:num`, part, part2, hyp2, hyp3, case_hyp2, sufficient26;
                qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient25;
                thus sum (1..x) (\n. B / &x * mangoldt n) <= &18 * B
                proof
                  exists y. B / &x * sum (1..x) mangoldt <= y /\ y <= &18 * B [sufficient23]
                  proof
                    take B / &x * &18 * &x;
                    thus B / &x * sum (1..x) mangoldt <= B / &x * &18 * &x
                    proof
                      &0 <= B / &x /\ sum (1..x) mangoldt <= &18 * &x [sufficient24] by (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN REWRITE_TAC [REWRITE_RULE [ETA_AX] PSI_BOUND]), part, part2, hyp2, hyp3, case_hyp2;
                    qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient24;
                    thus B / &x * &18 * &x <= &18 * B by ASM_SIMP_TAC
                      [REAL_FIELD `~(x = &0) ==> B / x * &18 * x = &18 * B`;
                      REAL_OF_NUM_EQ;
                      REAL_LE_REFL], case_hyp2;
                  end;
                  B / &x * sum (1..x) mangoldt <= &18 * B [sufficient22] by MATCH_MP_TAC REAL_LE_TRANS, sufficient23;
                qed by REWRITE_TAC [SUM_LMUL], sufficient22;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient21;
          end;
          sum (1..x)
          (\a.
               (norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
                norm (c a)) *
               abs (mangoldt a) / &a) <=
          &18 * B [sufficient19] by REWRITE_TAC [real_abs; MANGOLDT_POS_LE], sufficient20;
          sum (1..x)
          (\a.
               norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
               norm (c a) *
               abs (mangoldt a) / &a) <=
          &18 * B [sufficient18] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient19;
          sum (1..x)
          (\a.
               norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
               norm (c a) *
               abs (mangoldt a) *
               inv (&a)) <=
          &18 * B [sufficient17] by REWRITE_TAC [GSYM real_div], sufficient18;
          sum (1..x)
          (\a.
               norm (Lfunction c - vsum (1..x DIV a) (\k. c k * inv (Cx (&k)))) *
               norm (c a) *
               norm (Cx (mangoldt a)) *
               norm (inv (Cx (&a)))) <=
          &18 * B [sufficient16] by REWRITE_TAC [COMPLEX_NORM_INV; COMPLEX_NORM_CX; REAL_ABS_NUM], sufficient17;
          FINITE (1..x) /\
          sum (1..x)
          (\a.
               norm
               ((\x'.
                     (Lfunction c - vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                     c x' *
                     Cx (mangoldt x') *
                     inv (Cx (&x')))
               a)) <=
          &18 * B [sufficient15] by REWRITE_TAC [FINITE_NUMSEG; COMPLEX_NORM_MUL], sufficient16;
        qed by MATCH_MP_TAC VSUM_NORM_TRIANGLE, sufficient15;
      qed by ASM_SIMP_TAC [REAL_LT_MUL; REAL_OF_NUM_LT; ARITH], part, part2, hyp2, hyp3, sufficient14;
    end;
    (exists B.
         &0 < B /\
         (forall n.
              norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
              B / (&n + &1)))
    ==> (exists b.
             &0 < b /\
             (forall x.
                  norm
                  (vsum (1..x)
                  (\x'.
                       (Lfunction c -
                        vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                       c x' *
                       Cx (mangoldt x') *
                       inv (Cx (&x')))) <=
                  b)) [sufficient12] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), part, part2, sufficient13;
    (dirichlet_character d c /\ ~(c = chi_0 d)
     ==> (exists B.
              &0 < B /\
              (forall n.
                   norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                   B / (&n + &1))))
    ==> (exists b.
             &0 < b /\
             (forall x.
                  norm
                  (vsum (1..x)
                  (\x'.
                       (Lfunction c -
                        vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                       c x' *
                       Cx (mangoldt x') *
                       inv (Cx (&x')))) <=
                  b)) [sufficient11] by ASM_REWRITE_TAC [], part, part2, sufficient12;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (vsum (1..x)
             (\x'.
                  (Lfunction c -
                   vsum (1..x DIV x') (\k. c k * inv (Cx (&k)))) *
                  c x' *
                  Cx (mangoldt x') *
                  inv (Cx (&x')))) <=
             b) [sufficient10] by MP_TAC
      (SPECL [`d:num`; `c:num->complex`]
         LFUNCTION_PARTIAL_SUM_STRONG), part, part2, sufficient11;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (vsum (1..x)
             (\x'.
                  Lfunction c * c x' * Cx (mangoldt x') * inv (Cx (&x')) -
                  vsum (1..x DIV x') (\k. c k * inv (Cx (&k))) *
                  c x' *
                  Cx (mangoldt x') *
                  inv (Cx (&x')))) <=
             b) [sufficient9] by REWRITE_TAC [GSYM COMPLEX_SUB_RDISTRIB], sufficient10;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (vsum (1..x)
              (\x'. Lfunction c * c x' * Cx (mangoldt x') * inv (Cx (&x'))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n) (\k. c k * inv (Cx (&k))) *
                   c n *
                   Cx (mangoldt n) *
                   inv (Cx (&n)))) <=
             b) [sufficient8] by SIMP_TAC [GSYM VSUM_SUB; FINITE_NUMSEG], part, part2, sufficient9;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * inv (Cx (&n))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n) (\k. c k * inv (Cx (&k))) *
                   c n *
                   Cx (mangoldt n) *
                   inv (Cx (&n)))) <=
             b) [sufficient7] by SIMP_TAC [GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG], part, part2, sufficient8;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * inv (Cx (&n))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n)
                   (\k.
                        (c k * inv (Cx (&k))) *
                        c n *
                        Cx (mangoldt n) *
                        inv (Cx (&n))))) <=
             b) [sufficient6] by SIMP_TAC [VSUM_COMPLEX_RMUL; FINITE_NUMSEG], part, part2, sufficient7;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * inv (Cx (&n))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n)
                   (\k.
                        (c k * c n) *
                        Cx (mangoldt n) *
                        inv (Cx (&k)) *
                        inv (Cx (&n))))) <=
             b) [sufficient5] by ONCE_REWRITE_TAC
      [COMPLEX_RING
         `(ck * cn) * cm * k * n:complex = (ck * k) * (cn * cm * n)`], sufficient6;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * Cx (inv (&n))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n)
                   (\k.
                        (c k * c n) * Cx (mangoldt n) * Cx (inv (&(k * n)))))) <=
             b) [sufficient4] by REWRITE_TAC [GSYM REAL_OF_NUM_MUL; COMPLEX_INV_MUL; CX_MUL; CX_INV], sufficient5;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * Cx (inv (&n))) -
              vsum (1..x)
              (\n.
                   vsum (1..x DIV n)
                   (\k. c (k * n) * Cx (mangoldt n) * Cx (inv (&(k * n)))))) <=
             b) [sufficient3] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_MUL th]), part, part2, sufficient4;
    exists b.
        &0 < b /\
        (forall x.
             norm
             (Lfunction c *
              vsum (1..x) (\n. c n * Cx (mangoldt n) * Cx (inv (&n))) -
              vsum (1..x)
              (\n.
                   vsum {d | d divides n}
                   (\x. c n * Cx (mangoldt x) * Cx (inv (&n))))) <=
             b) [sufficient2] by REWRITE_TAC [VSUM_VSUM_DIVISORS], sufficient3;
  qed by SIMP_TAC
    [LOG_MANGOLDT_SUM;
    real_div;
    CX_MUL;
    GSYM VSUM_CX;
    FINITE_DIVISORS;
    LE_1;
    GSYM VSUM_COMPLEX_LMUL;
    GSYM VSUM_COMPLEX_RMUL], part, part2, sufficient2;
qed by REWRITE_TAC [BOUNDED_POS; SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV], sufficient;
|miz}));;

let SUMMABLE_CHARACTER_LOG_OVER_N = Miz3_inline.prove
 (`!c d. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> summable (from 1) (\n. c(n) * Cx(log(&n) / &n))`,
  ("@binding:100/dirichlet.ml:1006:4:SUMMABLE_CHARACTER_LOG_OVER_N:0", {miz|!c d. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((dirichlet_character :num->(num->real^2)->bool) (d :num))
     (c :num->real^2)))
   (((~) :bool->bool)
    ((((=) :(num->real^2)->(num->real^2)->bool) (c :num->real^2))
     ((chi_0 :num->num->real^2) (d :num))))))
 (((summable :(num->bool)->(num->real^2)->bool)
   ((from :num->num->bool)
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
  (\(n :num).
   (((complex_mul :real^2->real^2->real^2) ((c :num->real^2) (n :num)))
    ((Cx :real->real^2)
     (((real_div :real->real->real)
       ((log :real->real) ((real_of_num :num->real) (n :num))))
      ((real_of_num :num->real) (n :num)))))))))
proof
  let c be num->real^2;
  let d be num;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  (forall n.
       4 <= n
       ==> Re (Cx (log (&(n + 1)) / &(n + 1))) <= Re (Cx (log (&n) / &n))) /\
  ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially [sufficient4]
  proof
    thus forall n.
        4 <= n
        ==> Re (Cx (log (&(n + 1)) / &(n + 1))) <= Re (Cx (log (&n) / &n)) by SIMP_TAC [DECREASING_LOG_OVER_N; GSYM REAL_OF_NUM_ADD; RE_CX];
    thus ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially
    proof
      exists N.
          forall n. N <= n ==> clog (Cx (&n)) / Cx (&n) = Cx (log (&n) / &n) [sufficient7]
      proof
        take 1;
      qed by ASM_SIMP_TAC [CX_LOG; CX_DIV; LE_1; REAL_OF_NUM_LT];
      eventually
      (\x. (\n. clog (Cx (&n)) / Cx (&n)) x = (\n. Cx (log (&n) / &n)) x)
      sequentially [sufficient6] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient7;
      ((\n. clog (Cx (&n)) / Cx (&n)) --> Cx (&0)) sequentially
      ==> ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM_EVENTUALLY), sufficient6;
    qed by MP_TAC LIM_LOG_OVER_N, hyp, sufficient5;
  end;
  bounded {vsum (1..n) c | n IN (:num)} /\
  (forall n.
       4 <= n
       ==> Re (Cx (log (&(n + 1)) / &(n + 1))) <= Re (Cx (log (&n) / &n))) /\
  ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially [sufficient3] by FIRST_ASSUM
    (fun th -> REWRITE_TAC [MATCH_MP BOUNDED_LFUNCTION_PARTIAL_SUMS th]), hyp, sufficient4;
  bounded {vsum (1..n) c | n IN (:num)} /\
  (forall n. real (Cx (log (&n) / &n))) /\
  (forall n.
       4 <= n
       ==> Re (Cx (log (&(n + 1)) / &(n + 1))) <= Re (Cx (log (&n) / &n))) /\
  ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially [sufficient2] by REWRITE_TAC [REAL_CX], sufficient3;
  exists N m.
      bounded {vsum (m..n) c | n IN (:num)} /\
      (forall n. real (Cx (log (&n) / &n))) /\
      (forall n.
           N <= n
           ==> Re (Cx (log (&(n + 1)) / &(n + 1))) <=
               Re (Cx (log (&n) / &n))) /\
      ((\n. Cx (log (&n) / &n)) --> Cx (&0)) sequentially [sufficient] by MAP_EVERY EXISTS_TAC [`4`; `1`], hyp, sufficient2;
qed by MATCH_MP_TAC SERIES_DIRICHLET_COMPLEX, sufficient;
|miz}));;

let BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> bounded
              { Lfunction(c) *
                vsum(1..x) (\n. c(n) * Cx(mangoldt n / &n)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1020:4:BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> bounded
        {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | 
        x IN
        (:num)}
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  bounded
  {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
   vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)} [fact] by MATCH_MP BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT_LEMMA, hyp;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   (\(n :num).
    (((complex_mul :real^2->real^2->real^2) ((c :num->real^2) (n :num)))
     ((Cx :real->real^2)
      (((real_div :real->real->real)
        ((log :real->real) ((real_of_num :num->real) (n :num))))
       ((real_of_num :num->real) (n :num))))))) [fact2] by MATCH_MP SUMMABLE_CHARACTER_LOG_OVER_N, hyp;
  now [sufficient9]
    let n be num;
    thus exists x' x''.
        Lfunction c * vsum (1..n) (\n. c n * Cx (mangoldt n / &n)) =
        vsum (1..x') (\n. c n * Cx (log (&n) / &n)) +
        Lfunction c * vsum (1..x'') (\n. c n * Cx (mangoldt n / &n)) -
        vsum (1..x'') (\n. c n * Cx (log (&n) / &n)) by (REPEAT (EXISTS_TAC `n:num`) THEN VECTOR_ARITH_TAC), hyp;
  end;
  forall x.
      exists x' x''.
          Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) =
          vsum (1..x') (\n. c n * Cx (log (&n) / &n)) +
          Lfunction c * vsum (1..x'') (\n. c n * Cx (mangoldt n / &n)) -
          vsum (1..x'') (\n. c n * Cx (log (&n) / &n)) [sufficient8] by X_GEN_TAC `n:num`, hyp, sufficient9;
  forall x.
      x IN (:num)
      ==> Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) IN
          {x + y | x IN
                   IMAGE (\n. vsum (1..n) (\n. c n * Cx (log (&n) / &n)))
                   (:num) /\
                   y IN
                   IMAGE
                   (\x.
                        Lfunction c *
                        vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                        vsum (1..x) (\n. c n * Cx (log (&n) / &n)))
                   (:num)} [sufficient7] by REWRITE_TAC
    [IN_UNIV;
    IN_ELIM_THM;
    RIGHT_EXISTS_AND_THM;
    EXISTS_IN_IMAGE;
    GSYM CONJ_ASSOC], sufficient8;
  {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                (:num)} SUBSET
  {x + y | x IN
           {vsum (1..n) (\n. c n * Cx (log (&n) / &n)) | n IN (:num)} /\
           y IN
           {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
            vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)}} [sufficient6] by REWRITE_TAC [SIMPLE_IMAGE; SUBSET; FORALL_IN_IMAGE], sufficient7;
  bounded
  {x + y | x IN
           {vsum (1..n) (\n. c n * Cx (log (&n) / &n)) | n IN (:num)} /\
           y IN
           {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
            vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)}}
  ==> bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                    (:num)} [sufficient5] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] BOUNDED_SUBSET), sufficient6;
  bounded {vsum (1..n) (\n. c n * Cx (log (&n) / &n)) | n IN (:num)} /\
  bounded
  {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
   vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)}
  ==> bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                    (:num)} [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP BOUNDED_SUMS)), hyp, sufficient5;
  bounded {vsum (1..n) (\n. c n * Cx (log (&n) / &n)) | n IN (:num)}
  ==> bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
       vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)}
  ==> bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                    (:num)} [sufficient3] by REWRITE_TAC [IMP_IMP], sufficient4;
  ((((==>) :bool->bool->bool)
    (((summable :(num->bool)->(num->real^2)->bool)
      ((from :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (\(n :num).
      (((complex_mul :real^2->real^2->real^2)
        ((c :num->real^2) (n :num)))
       ((Cx :real->real^2)
        (((real_div :real->real->real)
          ((log :real->real) ((real_of_num :num->real) (n :num))))
         ((real_of_num :num->real) (n :num))))))))
   ((((==>) :bool->bool->bool)
     ((bounded :(real^2->bool)->bool)
      ((GSPEC :(real^2->bool)->real^2->bool)
       (\(v :real^2).
        (((?) :(num->bool)->bool)
         (\(x :num).
          ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
            ((((IN) :num->(num->bool)->bool) (x :num)) (UNIV :num->bool)))
           (((vector_sub :real^2->real^2->real^2)
             (((complex_mul :real^2->real^2->real^2)
               ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
              (((vsum :(num->bool)->(num->real^2)->real^2)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (x :num)))
               (\(n :num).
                (((complex_mul :real^2->real^2->real^2)
                  ((c :num->real^2) (n :num)))
                 ((Cx :real->real^2)
                  (((real_div :real->real->real)
                    ((mangoldt :num->real) (n :num)))
                   ((real_of_num :num->real) (n :num)))))))))
            (((vsum :(num->bool)->(num->real^2)->real^2)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (x :num)))
             (\(n :num).
              (((complex_mul :real^2->real^2->real^2)
                ((c :num->real^2) (n :num)))
               ((Cx :real->real^2)
                (((real_div :real->real->real)
                  ((log :real->real) ((real_of_num :num->real) (n :num))))
                 ((real_of_num :num->real) (n :num)))))))))))))))
    ((bounded :(real^2->bool)->bool)
     ((GSPEC :(real^2->bool)->real^2->bool)
      (\(v :real^2).
       (((?) :(num->bool)->bool)
        (\(x :num).
         ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
           ((((IN) :num->(num->bool)->bool) (x :num)) (UNIV :num->bool)))
          (((complex_mul :real^2->real^2->real^2)
            ((Lfunction :(num->real^2)->real^2) (c :num->real^2)))
           (((vsum :(num->bool)->(num->real^2)->real^2)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (x :num)))
            (\(n :num).
             (((complex_mul :real^2->real^2->real^2)
               ((c :num->real^2) (n :num)))
              ((Cx :real->real^2)
               (((real_div :real->real->real)
                 ((mangoldt :num->real) (n :num)))
                ((real_of_num :num->real) (n :num)))))))))))))))) [sufficient2] by DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_IMP_SUMS_BOUNDED)), hyp, sufficient3;
  bounded
  {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
   vsum (1..x) (\n. c n * Cx (log (&n) / &n)) | x IN (:num)}
  ==> bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                    (:num)} [sufficient] by MATCH_MP_TAC, sufficient2, fact2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let BOUNDED_DIRICHLET_MANGOLDT_NONZERO = Miz3_inline.prove
 (`!d c.
      dirichlet_character d c /\ ~(c = chi_0 d) /\ ~(Lfunction c = Cx(&0))
      ==> bounded { vsum(1..x) (\n. c n * Cx(mangoldt n / &n)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1037:4:BOUNDED_DIRICHLET_MANGOLDT_NONZERO:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d) /\ ~(Lfunction c = Cx (&0))
==> bounded
    {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)})
proof
  let d be num;
  let c be num->real^2;
  now [sufficient2]
    assume ~(Lfunction c = Cx (&0)) [hyp];
    thus dirichlet_character d c /\ ~(c = chi_0 d)
    ==> bounded
        {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)}
    proof
      (exists b.
           &0 < b /\
           (forall x.
                norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) *
                norm (Lfunction c) <=
                b))
      ==> (exists b.
               &0 < b /\
               (forall x.
                    norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b)) [sufficient6] by (ASM_SIMP_TAC [GSYM REAL_LE_RDIV_EQ; COMPLEX_NORM_NZ] THEN ASM_MESON_TAC [COMPLEX_NORM_NZ; REAL_LT_DIV]), hyp;
      (exists b.
           &0 < b /\
           (forall x.
                norm (Lfunction c) *
                norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
                b))
      ==> (exists b.
               &0 < b /\
               (forall x.
                    norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b)) [sufficient5] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient6;
      (exists b.
           &0 < b /\
           (forall x.
                norm
                (Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
                b))
      ==> (exists b.
               &0 < b /\
               (forall x.
                    norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b)) [sufficient4] by REWRITE_TAC [COMPLEX_NORM_MUL], sufficient5;
      bounded
      {Lfunction c * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                    (:num)}
      ==> bounded
          {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient3] by REWRITE_TAC [BOUNDED_POS; SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV], sufficient4;
    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP BOUNDED_LFUNCTION_DIRICHLET_MANGOLDT)), hyp, sufficient3;
  end;
  (dirichlet_character d c /\ ~(c = chi_0 d)) /\ ~(Lfunction c = Cx (&0))
  ==> bounded
      {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [CONJ_ASSOC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now a bound when the Lfunction is zero (hypothetically).                  *)
(* ------------------------------------------------------------------------- *)

let MANGOLDT_LOG_SUM = Miz3_inline.prove
 (`!n. 1 <= n
       ==> mangoldt(n) = --(sum {d | d divides n} (\d. mobius(d) * log(&d)))`,
  ("@binding:100/dirichlet.ml:1053:4:MANGOLDT_LOG_SUM:0", {miz|!n.
    1 <= n
    ==> mangoldt n =
        real_neg
        (sum {d | num_divides d n}
        (\d. real_mul (mobius d) (log (real_of_num d)))) [1]
proof
  let n be num;
  assume 1 <= n [2];
  !d.
      d IN {d | num_divides d n}
      ==> (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) d =
          (\x.
               real_mul (mobius x)
               (real_sub (log (real_of_num n)) (log (real_of_num x))))
          d [3]
  proof
    let d be num;
    !q.
    n DIV d = q
    ==> q * d = n
    ==> real_mul (mobius d) (log (real_of_num q)) =
    real_mul (mobius d)
    (real_sub (log (real_of_num n)) (log (real_of_num d))) [4]
    proof
      let q be num;
      assume n DIV d = q [5];
      d = 0
      ==> q = 0
      ==> q * d = n
      ==> real_mul (mobius d) (log (real_of_num q)) =
          real_mul (mobius d)
          (real_sub (log (real_of_num n)) (log (real_of_num d))) [6]
      proof
        assume d = 0 [7];
        assume q = 0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; LE_1]),2,5,8,7;
      ~(d = 0)
      ==> q = 0
      ==> q * d = n
      ==> real_mul (mobius d) (log (real_of_num q)) =
          real_mul (mobius d)
          (real_sub (log (real_of_num n)) (log (real_of_num d))) [9]
      proof
        assume ~(d = 0) [10];
        assume q = 0 [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; LE_1]),2,5,11,10;
      d = 0
      ==> ~(q = 0)
      ==> q * d = n
      ==> real_mul (mobius d) (log (real_of_num q)) =
          real_mul (mobius d)
          (real_sub (log (real_of_num n)) (log (real_of_num d))) [12]
      proof
        assume d = 0 [13];
        assume ~(q = 0) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [MULT_CLAUSES; LE_1]),2,5,14,13;
      ~(d = 0)
      ==> ~(q = 0)
      ==> q * d = n
      ==> real_mul (mobius d) (log (real_of_num q)) =
          real_mul (mobius d)
          (real_sub (log (real_of_num n)) (log (real_of_num d))) [15]
      proof
        assume ~(d = 0) [16];
        assume ~(q = 0) [17];
        ~(d = 0)
        ==> ~(q = 0)
        ==> (q * d) DIV d = q
        ==> 1 <= q * d
        ==> real_mul (mobius d) (log (real_of_num q)) =
            real_mul (mobius d)
            (real_sub (log (real_of_num (q * d)))
            (log (real_of_num d))) [18]
        proof
          assume ~(d = 0) [19];
          assume ~(q = 0) [20];
          assume (q * d) DIV d = q [21];
          assume 1 <= q * d [22];
          real_mul (mobius d) (log (real_of_num q)) =
          real_mul (mobius d)
          (real_sub
           (real_add (log (real_of_num q)) (log (real_of_num d)))
          (log (real_of_num d))) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),22,21,20,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_OF_NUM_MUL; LOG_MUL; REAL_OF_NUM_LT; LE_1]),22,21,20,19,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),2,5,17,16,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 4 (MAP_EVERY ASM_CASES_TAC [parse_term "q = 0"; parse_term "d = 0"]),2,5,6,9,12,15;
    n DIV d * d = n
    ==> real_mul (mobius d) (log (real_of_num (n DIV d))) =
    real_mul (mobius d)
    (real_sub (log (real_of_num n)) (log (real_of_num d))) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "q = n DIV d")),2,4;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; DIVIDES_DIV_MULT])),2,24;
  !x.
      x IN {d | num_divides d n}
      ==> (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) x =
          (\x.
               real_mul (mobius x)
               (real_sub (log (real_of_num n)) (log (real_of_num x))))
          x [25]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "d:num"))),2,3;
  sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) =
  sum {d | num_divides d n}
  (\x.
       real_mul (mobius x)
       (real_sub (log (real_of_num n)) (log (real_of_num x)))) [26]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_EQ),2,25;
  n = 1
  ==> real_mul (real_of_num 1) (log (real_of_num n)) = (real_of_num 0) [27]
  proof
    assume n = 1 [28];
    real_mul (real_of_num 1) (real_of_num 0) = (real_of_num 0) [29]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,28;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LOG_1]),2,28,29;
  ~(n = 1)
  ==> real_mul (real_of_num 0) (log (real_of_num n)) = (real_of_num 0) [30]
  proof
    assume ~(n = 1) [31];
  qed by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,31;
  real_mul (if n = 1 then (real_of_num 1) else (real_of_num 0))
  (log (real_of_num n)) =
  (real_of_num 0) [32]
    by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,27,30;
  real_sub
  (real_mul (if n = 1 then (real_of_num 1) else (real_of_num 0))
  (log (real_of_num n)))
  (sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num x)))) =
  real_neg
  (sum {d | num_divides d n}
  (\d. real_mul (mobius d) (log (real_of_num d)))) [33]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a = &0 ==> a - b = --b"))),2,32;
  real_sub
  (sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num n))))
  (sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num x)))) =
  real_neg
  (sum {d | num_divides d n}
  (\d. real_mul (mobius d) (log (real_of_num d)))) [34]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SUM_RMUL; REWRITE_RULE [ETA_AX] DIVISORSUM_MOBIUS]),2,33;
  sum {d | num_divides d n}
  (\x.
       real_mul (mobius x)
       (real_sub (log (real_of_num n)) (log (real_of_num x)))) =
  real_neg
  (sum {d | num_divides d n}
  (\d. real_mul (mobius d) (log (real_of_num d)))) [35]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_SUB_LDISTRIB; SUM_SUB; FINITE_DIVISORS; LE_1]),2,34;
  sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) =
  sum {d | num_divides d n}
  (\x.
       real_mul (mobius x)
       (real_sub (log (real_of_num n)) (log (real_of_num x)))) /\
  sum {d | num_divides d n}
  (\x.
       real_mul (mobius x)
       (real_sub (log (real_of_num n)) (log (real_of_num x)))) =
  real_neg
  (sum {d | num_divides d n}
  (\d. real_mul (mobius d) (log (real_of_num d)))) [36]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,26,35;
  ?y.
      sum {d | num_divides d n}
      (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) =
      y /\
      y =
      real_neg
      (sum {d | num_divides d n}
      (\d. real_mul (mobius d) (log (real_of_num d)))) [37]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "sum {d | d divides n} (\\x. mobius x * (log(&n) - log(&x)))")),2,36;
  sum {d | num_divides d n}
  (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) =
  real_neg
  (sum {d | num_divides d n}
  (\d. real_mul (mobius d) (log (real_of_num d)))) [38]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),2,37;
  (!n.
       1 <= n
       ==> mangoldt n =
           sum {d | num_divides d n}
           (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))))
  ==> sum {d | num_divides d n}
      (\x. real_mul (mobius x) (log (real_of_num (n DIV x)))) =
      real_neg
      (sum {d | num_divides d n}
      (\d. real_mul (mobius d) (log (real_of_num d)))) [39]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),2,38;
  ((!n.
        1 <= n
        ==> (\n. log (real_of_num n)) n =
            sum {d | num_divides d n} (\n. mangoldt n))
   ==> (!n.
            1 <= n
            ==> (\n. mangoldt n) n =
                sum {d | num_divides d n}
                (\d.
                     real_mul (mobius d)
                     ((\n. log (real_of_num n)) (n DIV d)))))
  ==> mangoldt n =
      real_neg
      (sum {d | num_divides d n}
      (\d. real_mul (mobius d) (log (real_of_num d)))) [40]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LOG_MANGOLDT_SUM; LE_1])),2,39;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "\\n. mangoldt n"; parse_term "\\n. log(&n)"]
     MOBIUS_INVERSION)),2,40;
|miz}));;

let BOUNDED_DIRICHLET_MANGOLDT_LEMMA = Miz3_inline.prove
 (`!d c x.
        dirichlet_character d c /\ ~(c = chi_0 d) /\ 1 <= x
        ==> Cx(log(&x)) + vsum (1..x) (\n. c(n) * Cx(mangoldt n / &n)) =
            vsum (1..x) (\n. c(n) / Cx(&n) *
                             vsum {d | d divides n}
                                  (\d. Cx(mobius(d) * log(&x / &d))))`,
  ("@binding:100/dirichlet.ml:1074:4:BOUNDED_DIRICHLET_MANGOLDT_LEMMA:0", {miz|!d c x. (dirichlet_character d c /\ ~(c = chi_0 d) /\ 1 <= x
==> Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) =
    vsum (1..x)
    (\n.
         c n / Cx (&n) *
         vsum {d | d divides n} (\d. Cx (mobius d * log (&x / &d)))))
proof
  let d be num;
  let c be num->real^2;
  let x be num;
  assume dirichlet_character d c /\ ~(c = chi_0 d) /\ 1 <= x [hyp];
  exists y.
      vsum (1..x)
      (\x'.
           c x' / Cx (&x') *
           vsum {d | d divides x'}
           (\x''.
                Cx (mobius x'' * log (&x / &x'')) +
                Cx (mobius x'' * log (&x'')))) =
      y /\
      y = Cx (log (&x)) [sufficient7]
  proof
    take vsum (1..x)
    (\n.
         c n / Cx (&n) *
         vsum {d | d divides n} (\d. Cx (mobius d * log (&x))));
    thus vsum (1..x)
    (\x'.
         c x' / Cx (&x') *
         vsum {d | d divides x'}
         (\x''.
              Cx (mobius x'' * log (&x / &x'')) +
              Cx (mobius x'' * log (&x'')))) =
    vsum (1..x)
    (\n.
         c n / Cx (&n) *
         vsum {d | d divides n} (\d. Cx (mobius d * log (&x))))
    proof
      now [sufficient14]
        let n be num;
        thus 1 <= n /\ n <= x
        ==> (\x'.
                 c x' / Cx (&x') *
                 vsum {d | d divides x'}
                 (\x''.
                      Cx (mobius x'' * log (&x / &x'')) +
                      Cx (mobius x'' * log (&x''))))
            n =
            (\n.
                 c n / Cx (&n) *
                 vsum {d | d divides n} (\d. Cx (mobius d * log (&x))))
            n
        proof
          assume 1 <= n /\ n <= x [hyp2];
          now [sufficient18]
            let m be num;
            thus m IN {d | d divides n}
            ==> (\x''.
                     Cx (mobius x'' * log (&x / &x'')) +
                     Cx (mobius x'' * log (&x'')))
                m =
                (\d. Cx (mobius d * log (&x))) m
            proof
              m divides n
              ==> Cx (mobius m * log (&x / &m)) + Cx (mobius m * log (&m)) =
                  Cx (mobius m * log (&x)) [sufficient19]
              proof
                assume m divides n [hyp3];
                log (&x / &m) + log (&m) = log (&x) [sufficient22]
                proof
                  cases;
                  suppose m = 0 [case_hyp];
                  qed by ASM_MESON_TAC [DIVIDES_ZERO; LE_1], hyp, hyp2, hyp3, case_hyp;
                  suppose ~(m = 0) [case_hyp2];
                  qed by (ASM_SIMP_TAC [LOG_DIV; REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp2;
                end;
                Cx (log (&x / &m)) + Cx (log (&m)) = Cx (log (&x)) [sufficient21] by REWRITE_TAC [GSYM CX_ADD; CX_INJ], sufficient22;
                Cx (mobius m) * (Cx (log (&x / &m)) + Cx (log (&m))) =
                Cx (mobius m) * Cx (log (&x)) [sufficient20] by AP_TERM_TAC, sufficient21;
              qed by REWRITE_TAC [CX_MUL; GSYM COMPLEX_ADD_LDISTRIB], sufficient20;
            qed by REWRITE_TAC [IN_ELIM_THM], sufficient19;
          end;
          forall x'.
              x' IN {d | d divides n}
              ==> (\x''.
                       Cx (mobius x'' * log (&x / &x'')) +
                       Cx (mobius x'' * log (&x'')))
                  x' =
                  (\d. Cx (mobius d * log (&x))) x' [sufficient17] by X_GEN_TAC `m:num`, hyp, hyp2, sufficient18;
          vsum {d | d divides n}
          (\x''.
               Cx (mobius x'' * log (&x / &x'')) + Cx (mobius x'' * log (&x''))) =
          vsum {d | d divides n} (\d. Cx (mobius d * log (&x))) [sufficient16] by MATCH_MP_TAC VSUM_EQ, sufficient17;
          c n / Cx (&n) *
          vsum {d | d divides n}
          (\x''.
               Cx (mobius x'' * log (&x / &x'')) + Cx (mobius x'' * log (&x''))) =
          c n / Cx (&n) * vsum {d | d divides n} (\d. Cx (mobius d * log (&x))) [sufficient15] by AP_TERM_TAC, sufficient16;
        qed by REWRITE_TAC [], sufficient15;
      end;
      forall x'.
          1 <= x' /\ x' <= x
          ==> (\x'.
                   c x' / Cx (&x') *
                   vsum {d | d divides x'}
                   (\x''.
                        Cx (mobius x'' * log (&x / &x'')) +
                        Cx (mobius x'' * log (&x''))))
              x' =
              (\n.
                   c n / Cx (&n) *
                   vsum {d | d divides n} (\d. Cx (mobius d * log (&x))))
              x' [sufficient13] by X_GEN_TAC `n:num`, hyp, sufficient14;
    qed by MATCH_MP_TAC VSUM_EQ_NUMSEG, sufficient13;
    thus vsum (1..x)
    (\n.
         c n / Cx (&n) *
         vsum {d | d divides n} (\d. Cx (mobius d * log (&x)))) =
    Cx (log (&x))
    proof
      (dirichlet_character d c ==> c 1 = Cx (&1))
      ==> c 1 / Cx (&1) * Cx (&1) * Cx (log (&x)) = Cx (log (&x)) [sufficient12] by ASM_SIMP_TAC [COMPLEX_MUL_LID; COMPLEX_DIV_1], hyp;
      c 1 / Cx (&1) * Cx (&1) * Cx (log (&x)) = Cx (log (&x)) [sufficient11] by MP_TAC
        (SPECL [`d:num`; `c:num->complex`]
           DIRICHLET_CHARACTER_EQ_1), hyp, sufficient12;
      vsum (1..x)
      (\n.
           if n = 1 then c 1 / Cx (&1) * Cx (&1) * Cx (log (&x)) else Cx (&0)) =
      Cx (log (&x)) [sufficient10] by ASM_SIMP_TAC [VSUM_DELTA; GSYM COMPLEX_VEC_0; IN_NUMSEG; LE_REFL], hyp, sufficient11;
      vsum (1..x)
      (\n. c n / Cx (&n) * Cx (if n = 1 then &1 else &0) * Cx (log (&x))) =
      Cx (log (&x)) [sufficient9] by SIMP_TAC [COND_RAND; COND_RATOR; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO], hyp, sufficient10;
      vsum (1..x)
      (\n. c n / Cx (&n) * Cx (sum {d | d divides n} mobius) * Cx (log (&x))) =
      Cx (log (&x)) [sufficient8] by SIMP_TAC [REWRITE_RULE [ETA_AX] DIVISORSUM_MOBIUS], hyp, sufficient9;
    qed by SIMP_TAC [FINITE_DIVISORS; CX_MUL; SUM_RMUL; LE_1; VSUM_CX], hyp, sufficient8;
  end;
  vsum (1..x)
  (\x'.
       c x' / Cx (&x') *
       vsum {d | d divides x'}
       (\x''.
            Cx (mobius x'' * log (&x / &x'')) +
            Cx (mobius x'' * log (&x'')))) =
  Cx (log (&x)) [sufficient6] by MATCH_MP_TAC EQ_TRANS, sufficient7;
  vsum (1..x)
  (\x'.
       c x' / Cx (&x') *
       (vsum {d | d divides x'} (\d. Cx (mobius d * log (&x / &d))) +
        vsum {d | d divides x'} (\x. Cx (mobius x * log (&x))))) =
  Cx (log (&x)) [sufficient5] by SIMP_TAC [GSYM VSUM_ADD; FINITE_DIVISORS; LE_1], hyp, sufficient6;
  vsum (1..x)
  (\x'.
       c x' / Cx (&x') *
       vsum {d | d divides x'} (\d. Cx (mobius d * log (&x / &d))) -
       c x' *
       --vsum {d | d divides x'} (\x. Cx (mobius x * log (&x))) /
       Cx (&x')) =
  Cx (log (&x)) [sufficient4] by REWRITE_TAC
    [SIMPLE_COMPLEX_ARITH
       `c / d * x - c * --y / d:complex = c / d * (x + y)`], sufficient5;
  vsum (1..x)
  (\x'.
       c x' / Cx (&x') *
       vsum {d | d divides x'} (\d. Cx (mobius d * log (&x / &d))) -
       c x' *
       Cx (--sum {d | d divides x'} (\d. mobius d * log (&d)) / &x')) =
  Cx (log (&x)) [sufficient3] by SIMP_TAC [CX_NEG; CX_DIV; GSYM VSUM_CX; FINITE_NUMSEG; FINITE_DIVISORS; LE_1], hyp, sufficient4;
  vsum (1..x)
  (\n.
       c n / Cx (&n) *
       vsum {d | d divides n} (\d. Cx (mobius d * log (&x / &d)))) -
  vsum (1..x)
  (\n. c n * Cx (--sum {d | d divides n} (\d. mobius d * log (&d)) / &n)) =
  Cx (log (&x)) [sufficient2] by SIMP_TAC [GSYM VSUM_SUB; FINITE_NUMSEG], hyp, sufficient3;
  Cx (log (&x)) +
  vsum (1..x)
  (\n. c n * Cx (--sum {d | d divides n} (\d. mobius d * log (&d)) / &n)) =
  vsum (1..x)
  (\n.
       c n / Cx (&n) *
       vsum {d | d divides n} (\d. Cx (mobius d * log (&x / &d)))) [sufficient] by MATCH_MP_TAC (COMPLEX_RING `c - b = a ==> (a:complex) + b = c`), sufficient2;
qed by ASM_SIMP_TAC [MANGOLDT_LOG_SUM], hyp, sufficient;
|miz}));;

let SUM_LOG_OVER_X_BOUND = Miz3_inline.prove
 (`!x. abs(sum(1..x) (\n. log(&x / &n) / &x)) <= &4`,
  ("@binding:100/dirichlet.ml:1109:4:SUM_LOG_OVER_X_BOUND:0", {miz|forall x. abs (sum (1..x) (\n. log (&x / &n) / &x)) <= &4
proof
  let x be num;
  cases;
  suppose x = 0 [case_hyp];
  qed by ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG; ARITH_EQ; REAL_ABS_NUM; REAL_POS], case_hyp;
  suppose ~(x = 0) [case_hyp2];
    exists y. abs (sum (1..x) (\n. log (&x / &n))) <= y /\ y <= &4 * &x [sufficient3]
    proof
      take sum (1..x) (\n. abs (log (&x / &n)));
      abs (log (&(FACT x)) - (&x * log (&x) - &x + &1)) <= &2 * log (&x) [fact] by MATCH_MP LOG_FACT_BOUNDS, case_hyp2;
      &1 <= &x /\ log (&x) <= &x [sufficient10] by ASM_SIMP_TAC [REAL_OF_NUM_LE; LE_1; LOG_LE_REFL], case_hyp2;
      &2 * log (&x) + abs (&x) + &1 <= &4 * &x [sufficient9] by MATCH_MP_TAC
        (REAL_ARITH
           `&1 <= x /\ l <= x ==> &2 * l + abs(x) + &1 <= &4 * x`), sufficient10;
      abs (log (&(FACT x)) - (&x * log (&x) - &x + &1)) <= &2 * log (&x)
      ==> &x * log (&x) - log (&(FACT x)) <= &4 * &x [sufficient8] by MATCH_MP_TAC
        (REAL_ARITH
           `&2 * l + abs(x) + &1 <= b
          ==> abs(lf - (xl - x + &1)) <= &2 * l
              ==> xl - lf <= b`), sufficient9;
      &x * log (&x) - log (&(FACT x)) <= &4 * &x [sufficient7] by MATCH_MP_TAC, sufficient8, fact;
      sum (1..x) (\n. log (&x)) - log (&(FACT x)) <= &4 * &x [sufficient6] by REWRITE_TAC [SUM_CONST_NUMSEG; ADD_SUB], sufficient7;
      sum (1..x) (\n. log (&x) - log (&n)) <= &4 * &x [sufficient5] by REWRITE_TAC [SUM_SUB_NUMSEG; GSYM LOG_FACT], sufficient6;
      sum (1..x) (\n. abs (log (&x / &n))) <= &4 * &x [sufficient4] by ASM_SIMP_TAC
        [real_abs;
        LOG_POS;
        REAL_LE_RDIV_EQ;
        REAL_OF_NUM_LT;
        LE_1;
        REAL_MUL_LID;
        REAL_OF_NUM_LE;
        LOG_DIV], case_hyp2, sufficient5;
    qed by REWRITE_TAC [SUM_ABS_NUMSEG], sufficient4;
    abs (sum (1..x) (\n. log (&x / &n))) <= &4 * &x [sufficient2] by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
    abs (sum (1..x) (\n. log (&x * inv (&n)))) * inv (&x) <= &4 [sufficient] by ASM_SIMP_TAC [GSYM real_div; REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1], case_hyp2, sufficient2;
  qed by SIMP_TAC [real_div; SUM_RMUL; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM], case_hyp2, sufficient;
end;
|miz}));;

let BOUNDED_DIRICHLET_MANGOLDT_ZERO = Miz3_inline.prove
 (`!d c.
      dirichlet_character d c /\ ~(c = chi_0 d) /\ Lfunction c = Cx(&0)
      ==> bounded { vsum(1..x) (\n. c n * Cx(mangoldt n / &n)) +
                    Cx(log(&x)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1132:4:BOUNDED_DIRICHLET_MANGOLDT_ZERO:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d) /\ Lfunction c = Cx (&0)
    ==> bounded
        {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) + Cx (log (&x)) | 
        x IN
        (:num)}
proof
  forall d c.
      dirichlet_character d c /\ ~(c = chi_0 d) /\ Lfunction c = Cx (&0)
      ==> bounded
          {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | 
          x IN
          (:num)} [sufficient]
  proof
    let d be num;
    let c be num->real^2;
    assume dirichlet_character d c /\ ~(c = chi_0 d) /\ Lfunction c = Cx (&0) [hyp];
    dirichlet_character d c [part] by MESON_TAC, hyp;
    ~(c = chi_0 d) [part2] by MESON_TAC, hyp;
    Lfunction c = Cx (&0) [part3] by MESON_TAC, hyp;
    now [sufficient4]
      let B be real;
      assume &0 < B [hyp2];
      assume forall n. norm (vsum (1..n) (\n. c n / Cx (&n))) <= B / (&n + &1) [hyp3];
      thus bounded
      {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                      (:num)}
      proof
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          (c n * Cx (mobius n) / Cx (&n)) *
                          Cx (log (&x / &n)) *
                          vsum (1..x DIV n) (\k. c k / Cx (&k)))) <=
                     b) [sufficient18]
        proof
          take &4 * B;
          forall x.
              1 <= x
              ==> norm
                  (vsum (1..x)
                  (\n.
                       (c n * Cx (mobius n) / Cx (&n)) *
                       Cx (log (&x / &n)) *
                       vsum (1..x DIV n) (\k. c k / Cx (&k)))) <=
                  &4 * B [sufficient19]
          proof
            let x be num;
            assume 1 <= x [hyp4];
            exists y.
                sum (1..x)
                (\a.
                     norm
                     ((c a * Cx (mobius a) / Cx (&a)) *
                      Cx (log (&x / &a)) *
                      vsum (1..x DIV a) (\k. c k / Cx (&k)))) <=
                y /\
                y <= &4 * B [sufficient22]
            proof
              take sum (1..x) (\n. inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1));
              thus sum (1..x)
              (\a.
                   norm
                   ((c a * Cx (mobius a) / Cx (&a)) *
                    Cx (log (&x / &a)) *
                    vsum (1..x DIV a) (\k. c k / Cx (&k)))) <=
              sum (1..x) (\n. inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1))
              proof
                now [sufficient41]
                  let n be num;
                  thus 1 <= n /\ n <= x
                  ==> (\a.
                           norm
                           ((c a * Cx (mobius a) / Cx (&a)) *
                            Cx (log (&x / &a)) *
                            vsum (1..x DIV a) (\k. c k / Cx (&k))))
                      n <=
                      (\n. inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1)) n
                  proof
                    assume 1 <= n /\ n <= x [hyp6];
                    1 <= n [part6] by MESON_TAC, hyp6;
                    n <= x [part7] by MESON_TAC, hyp6;
                    norm (c n * Cx (mobius n) / Cx (&n)) <= inv (&n) /\
                    norm (Cx (log (&x / &n)) * vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                    log (&x / &n) * B / (&(x DIV n) + &1) [sufficient45]
                    proof
                      thus norm (c n * Cx (mobius n) / Cx (&n)) <= inv (&n)
                      proof
                        (if coprime (d,n) then &1 else &0) * abs (mobius n) / abs (&n) <=
                        inv (&n) [sufficient52]
                        proof
                          cases;
                          suppose coprime (d,n) [case_hyp];
                            abs (mobius n) / &n <= inv (&n) [sufficient53] by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_FIELD `&1 <= n ==> inv(n) * n = &1`; REAL_OF_NUM_LE; REAL_ABS_MOBIUS], part, part2, part3, hyp2, hyp3, hyp4, part6, part7, case_hyp;
                            &1 * abs (mobius n) / abs (&n) <= inv (&n) [reduced] by REWRITE_TAC [REAL_MUL_LID; REAL_ABS_NUM], sufficient53;
                          qed by REWRITE_TAC, case_hyp, reduced;
                          suppose ~coprime (d,n) [case_hyp2];
                          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_LZERO; REAL_LE_INV_EQ; REAL_POS]), part, part2, part3, hyp2, hyp3, hyp4, part6, part7, case_hyp2;
                        end;
                        norm (c n) * abs (mobius n) / abs (&n) <= inv (&n) [sufficient51] by FIRST_ASSUM (fun t -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM t]), part, part2, part3, hyp2, hyp3, hyp4, part6, part7, sufficient52;
                      qed by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX], sufficient51;
                      thus norm (Cx (log (&x / &n)) * vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                      log (&x / &n) * B / (&(x DIV n) + &1)
                      proof
                        &0 <= log (&x / &n) [sufficient50] by ASM_SIMP_TAC
                          [LOG_POS;
                          REAL_LE_RDIV_EQ;
                          REAL_OF_NUM_LT;
                          LE_1;
                          REAL_MUL_LID;
                          REAL_OF_NUM_LE], part, part2, part3, hyp2, hyp3, hyp4, part6, part7;
                        abs (log (&x / &n)) <= log (&x / &n) [sufficient49] by SIMP_TAC [REAL_ARITH `abs x <= x <=> &0 <= x`], part, part2, part3, hyp2, hyp3, hyp4, part6, part7, sufficient50;
                        abs (log (&x / &n)) <= log (&x / &n) /\
                        norm (vsum (1..x DIV n) (\k. c k / Cx (&k))) <= B / (&(x DIV n) + &1) [sufficient48] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, hyp4, part6, part7, sufficient49;
                        &0 <= abs (log (&x / &n)) /\
                        abs (log (&x / &n)) <= log (&x / &n) /\
                        &0 <= norm (vsum (1..x DIV n) (\k. c k / Cx (&k))) /\
                        norm (vsum (1..x DIV n) (\k. c k / Cx (&k))) <= B / (&(x DIV n) + &1) [sufficient47] by SIMP_TAC [REAL_ABS_POS; NORM_POS_LE], part, part2, part3, hyp2, hyp3, hyp4, part6, part7, sufficient48;
                        abs (log (&x / &n)) * norm (vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                        log (&x / &n) * B / (&(x DIV n) + &1) [sufficient46] by MATCH_MP_TAC REAL_LE_MUL2, sufficient47;
                      qed by SIMP_TAC [COMPLEX_NORM_CX; COMPLEX_NORM_MUL], part, part2, part3, hyp2, hyp3, hyp4, part6, part7, sufficient46;
                    end;
                    &0 <= norm (c n * Cx (mobius n) / Cx (&n)) /\
                    norm (c n * Cx (mobius n) / Cx (&n)) <= inv (&n) /\
                    &0 <= norm (Cx (log (&x / &n)) * vsum (1..x DIV n) (\k. c k / Cx (&k))) /\
                    norm (Cx (log (&x / &n)) * vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                    log (&x / &n) * B / (&(x DIV n) + &1) [sufficient44] by REWRITE_TAC [NORM_POS_LE], sufficient45;
                    norm (c n * Cx (mobius n) / Cx (&n)) *
                    norm (Cx (log (&x / &n)) * vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                    inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1) [sufficient43] by MATCH_MP_TAC REAL_LE_MUL2, sufficient44;
                    norm
                    ((c n * Cx (mobius n) / Cx (&n)) *
                     Cx (log (&x / &n)) *
                     vsum (1..x DIV n) (\k. c k / Cx (&k))) <=
                    inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1) [sufficient42] by ONCE_REWRITE_TAC [COMPLEX_NORM_MUL], sufficient43;
                  qed by REWRITE_TAC [], sufficient42;
                end;
                forall i.
                    1 <= i /\ i <= x
                    ==> (\a.
                             norm
                             ((c a * Cx (mobius a) / Cx (&a)) *
                              Cx (log (&x / &a)) *
                              vsum (1..x DIV a) (\k. c k / Cx (&k))))
                        i <=
                        (\n. inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1)) i [sufficient40] by X_GEN_TAC `n:num`, part, part2, part3, hyp2, hyp3, hyp4, sufficient41;
              qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient40;
              thus sum (1..x) (\n. inv (&n) * log (&x / &n) * B / (&(x DIV n) + &1)) <=
              &4 * B
              proof
                exists y.
                    sum (1..x)
                    (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) <=
                    y /\
                    y <= &4 [sufficient26]
                proof
                  take sum (1..x) (\n. log (&x / &n) / &x);
                  now [sufficient29]
                    let n be num;
                    thus 1 <= n /\ n <= x
                    ==> (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) n <=
                        (\n. log (&x / &n) / &x) n
                    proof
                      assume 1 <= n /\ n <= x [hyp5];
                      1 <= n [part4] by MESON_TAC, hyp5;
                      n <= x [part5] by MESON_TAC, hyp5;
                      x <= (x DIV n + 1) * n [sufficient39] by (MP_TAC (SPECL [`x:num`; `n:num`] DIVISION) THEN ASM_ARITH_TAC), part, part2, part3, hyp2, hyp3, hyp4, part4, part5;
                      &x <= (&(x DIV n) + &1) * &n [sufficient38] by REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE], sufficient39;
                      &x / &n <= &(x DIV n) + &1 [sufficient37] by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1], part, part2, part3, hyp2, hyp3, hyp4, part4, part5, sufficient38;
                      &0 < &x * inv (&n) /\ &x * inv (&n) <= &(x DIV n) + &1 [sufficient36] by ASM_SIMP_TAC [GSYM real_div; REAL_LT_DIV; REAL_OF_NUM_LT; LE_1], part, part2, part3, hyp2, hyp3, hyp4, part4, part5, sufficient37;
                      inv (&(x DIV n) + &1) <= inv (&x * inv (&n)) [sufficient35] by MATCH_MP_TAC REAL_LE_INV2, sufficient36;
                      inv (&(x DIV n) + &1) <= inv (&x) * inv (inv (&n)) [sufficient34] by REWRITE_TAC [GSYM REAL_INV_MUL], sufficient35;
                      inv (&(x DIV n) + &1) <= inv (&x) * &n [sufficient33] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_INV_INV], part, part2, part3, hyp2, hyp3, hyp4, part4, part5, sufficient34;
                      inv (&(x DIV n) + &1) / &n <= inv (&x) [sufficient32] by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1], part, part2, part3, hyp2, hyp3, hyp4, part4, part5, sufficient33;
                      &0 <= log (&x * inv (&n)) /\
                      inv (&(x DIV n) + &1) * inv (&n) <= inv (&x) [sufficient31] by ASM_SIMP_TAC
                        [GSYM real_div;
                        LOG_POS;
                        REAL_LE_RDIV_EQ;
                        REAL_OF_NUM_LT;
                        LE_1;
                        REAL_MUL_LID;
                        REAL_OF_NUM_LE], part, part2, part3, hyp2, hyp3, hyp4, part4, part5, sufficient32;
                      log (&x * inv (&n)) * inv (&(x DIV n) + &1) * inv (&n) <=
                      log (&x * inv (&n)) * inv (&x) [sufficient30] by MATCH_MP_TAC REAL_LE_LMUL, sufficient31;
                    qed by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient30;
                  end;
                  forall i.
                      1 <= i /\ i <= x
                      ==> (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n))
                          i <=
                          (\n. log (&x / &n) / &x) i [sufficient28] by X_GEN_TAC `n:num`, part, part2, part3, hyp2, hyp3, hyp4, sufficient29;
                  sum (1..x)
                  (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) <=
                  sum (1..x) (\n. log (&x / &n) / &x) [sufficient27] by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient28;
                qed by ASM_SIMP_TAC
                  [REAL_ARITH `abs x <= a ==> x <= a`; SUM_LOG_OVER_X_BOUND], part, part2, part3, hyp2, hyp3, hyp4, sufficient27;
                sum (1..x)
                (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) <=
                &4 [sufficient25] by MATCH_MP_TAC REAL_LE_TRANS, sufficient26;
                sum (1..x)
                (\n. (log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) *
                B <=
                &4 * B [sufficient24] by ASM_SIMP_TAC [REAL_LE_RMUL_EQ], part, part2, part3, hyp2, hyp3, hyp4, sufficient25;
                sum (1..x)
                (\n. ((log (&x * inv (&n)) * inv (&(x DIV n) + &1)) * inv (&n)) * B) <=
                &4 * B [sufficient23] by REWRITE_TAC [SUM_RMUL], sufficient24;
              qed by SIMP_TAC
                [real_div; REAL_RING `a * l * B * i:real = ((l * i) * a) * B`], part, part2, part3, hyp2, hyp3, hyp4, sufficient23;
            end;
            sum (1..x)
            (\a.
                 norm
                 ((c a * Cx (mobius a) / Cx (&a)) *
                  Cx (log (&x / &a)) *
                  vsum (1..x DIV a) (\k. c k / Cx (&k)))) <=
            &4 * B [sufficient21] by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
            FINITE (1..x) /\
            sum (1..x)
            (\a.
                 norm
                 ((\n.
                       (c n * Cx (mobius n) / Cx (&n)) *
                       Cx (log (&x / &n)) *
                       vsum (1..x DIV n) (\k. c k / Cx (&k)))
                 a)) <=
            &4 * B [sufficient20] by REWRITE_TAC [FINITE_NUMSEG], sufficient21;
          qed by MATCH_MP_TAC VSUM_NORM_TRIANGLE, sufficient20;
        qed by ASM_SIMP_TAC [REAL_LT_MUL; REAL_OF_NUM_LT; ARITH], part, part2, part3, hyp2, hyp3, sufficient19;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum (1..x DIV n)
                          (\k.
                               (c n * Cx (mobius n) / Cx (&n)) *
                               Cx (log (&x / &n)) *
                               c k / Cx (&k)))) <=
                     b) [sufficient17] by SIMP_TAC [VSUM_COMPLEX_LMUL; FINITE_NUMSEG], part, part2, part3, hyp2, hyp3, sufficient18;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum (1..x DIV n)
                          (\k.
                               (c n * Cx (mobius n) * inv (Cx (&n))) *
                               Cx (log (&x / &n)) *
                               c k *
                               inv (Cx (&k))))) <=
                     b) [sufficient16] by REWRITE_TAC [GSYM complex_div], sufficient17;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum (1..x DIV n)
                          (\k.
                               ((c k * c n) * inv (Cx (&k)) * inv (Cx (&n))) *
                               Cx (mobius n) *
                               Cx (log (&x / &n))))) <=
                     b) [sufficient15] by ONCE_REWRITE_TAC
          [COMPLEX_RING
             `((ck * cn) * k' * n') * m * l = (cn * m * n') * l * (ck * k')`], sufficient16;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum (1..x DIV n)
                          (\k.
                               (c k * c n) / Cx (&(k * n)) *
                               Cx (mobius n * log (&x / &n))))) <=
                     b) [sufficient14] by REWRITE_TAC [GSYM REAL_OF_NUM_MUL; CX_MUL; complex_div; COMPLEX_INV_MUL], sufficient15;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum (1..x DIV n)
                          (\k.
                               c (k * n) / Cx (&(k * n)) *
                               Cx (mobius n * log (&x / &n))))) <=
                     b) [sufficient13] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_MUL th]), part, part2, part3, hyp2, hyp3, sufficient14;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          vsum {d | d divides n}
                          (\x'.
                               c n / Cx (&n) * Cx (mobius x' * log (&x / &x'))))) <=
                     b) [sufficient12] by REWRITE_TAC [VSUM_VSUM_DIVISORS], sufficient13;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (vsum (1..x)
                     (\n.
                          c n / Cx (&n) *
                          vsum {d | d divides n}
                          (\d. Cx (mobius d * log (&x / &d))))) <=
                     b) [sufficient11] by SIMP_TAC [GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS; LE_1], part, part2, part3, hyp2, hyp3, sufficient12;
        (forall x.
             1 <= x
             ==> Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) =
                 vsum (1..x)
                 (\n.
                      c n / Cx (&n) *
                      vsum {d | d divides n}
                      (\d. Cx (mobius d * log (&x / &d)))))
        ==> (exists b.
                 &0 < b /\
                 (forall x.
                      1 <= x
                      ==> norm
                          (vsum (1..x)
                          (\n.
                               c n / Cx (&n) *
                               vsum {d | d divides n}
                               (\d. Cx (mobius d * log (&x / &d))))) <=
                          b)) [sufficient10] by DISCH_THEN (K ALL_TAC), part, part2, part3, hyp2, hyp3, sufficient11;
        (forall x.
             dirichlet_character d c /\ ~(c = chi_0 d) /\ 1 <= x
             ==> Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) =
                 vsum (1..x)
                 (\n.
                      c n / Cx (&n) *
                      vsum {d | d divides n}
                      (\d. Cx (mobius d * log (&x / &d)))))
        ==> (exists b.
                 &0 < b /\
                 (forall x.
                      1 <= x
                      ==> norm
                          (Cx (log (&x)) +
                           vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
                          b)) [sufficient9] by ASM_SIMP_TAC [], part, part2, part3, hyp2, hyp3, sufficient10;
        exists b.
            &0 < b /\
            (forall x.
                 1 <= x
                 ==> norm
                     (Cx (log (&x)) +
                      vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
                     b) [sufficient8] by MP_TAC
          (SPECL [`d:num`; `c:num->complex`]
             BOUNDED_DIRICHLET_MANGOLDT_LEMMA), part, part2, part3, hyp2, hyp3, sufficient9;
        bounded
        (IMAGE
         (\x. Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))
        {x | 1 <= x}) [sufficient7] by REWRITE_TAC [BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM], sufficient8;
        bounded
        {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | 1 <= x} [sufficient6] by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient7;
        bounded
        ((Cx (log (&0)) + vsum (1..0) (\n. c n * Cx (mangoldt n / &n))) INSERT
         {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | ~(x =
                                                                           0)}) [sufficient5] by REWRITE_TAC [BOUNDED_INSERT; ARITH_RULE `~(n = 0) <=> 1 <= n`], sufficient6;
      qed by SIMP_TAC
        [SET_RULE `{f x | x IN (:num)} = f 0 INSERT {f x | ~(x = 0)}`], part, part2, part3, hyp2, hyp3, sufficient5;
    end;
    (exists B.
         &0 < B /\
         (forall n.
              norm (vsum (1..n) (\n. c n / Cx (&n))) <= B / (&n + &1)))
    ==> bounded
        {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                        (:num)} [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), part, part2, part3, sufficient4;
    (dirichlet_character d c /\ ~(c = chi_0 d)
     ==> (exists B.
              &0 < B /\
              (forall n.
                   norm (Lfunction c - vsum (1..n) (\n. c n / Cx (&n))) <=
                   B / (&n + &1))))
    ==> bounded
        {Cx (log (&x)) + vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                        (:num)} [sufficient2] by ASM_REWRITE_TAC [COMPLEX_SUB_LZERO; NORM_NEG], part, part2, part3, sufficient3;
  qed by MP_TAC
    (SPECL [`d:num`; `c:num->complex`]
       LFUNCTION_PARTIAL_SUM_STRONG), part, part2, part3, sufficient2;
qed by ONCE_REWRITE_TAC [COMPLEX_ADD_SYM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the analogous result for the principal character.                     *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL_LEMMA = Miz3_inline.prove
 (`!d. 1 <= d
       ==> norm(vsum(1..x) (\n. (chi_0 d n - Cx(&1)) * Cx(mangoldt n / &n)))
            <= sum {p | prime p /\ p divides d} (\p. log(&p))`,
  ("@binding:100/dirichlet.ml:1203:4:BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL_LEMMA:0", {miz|parameter x be num;
!d.
    1 <= d
    ==> real_le
        (vector_norm
        (vsum (1..x)
        (\n.
             complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
             (Cx (real_div (mangoldt n) (real_of_num n))))))
        (sum {p | prime p /\ num_divides p d}
        (\p. log (real_of_num p))) [1]
proof
  let d be num;
  assume 1 <= d [2];
  !p.
      p IN {p | prime p /\ num_divides p d}
      ==> FINITE {k | 1 <= k /\ p EXP k <= x} [3]
  proof
    let p be num;
    num_divides p d ==> prime p ==> FINITE {k | 1 <= k /\ p EXP k <= x} [4]
    proof
      assume num_divides p d [5];
      assume prime p [6];
      !k. 1 <= k /\ p EXP k <= x ==> k <= x [7]
      proof
        let k be num;
        p EXP k <= x ==> 1 <= k ==> k <= x [8]
        proof
          assume p EXP k <= x [9];
          assume 1 <= k [10];
          k <= 2 EXP k /\ 2 EXP k <= p EXP k [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_POW2_REFL; LT_IMP_LE; EXP_MONO_LE; PRIME_GE_2]),2,6,5,10,9;
          ?n. k <= n /\ n <= p EXP k [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP k")),2,6,5,10,9,11;
          k <= p EXP k [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,6,5,10,9,12;
          k <= p EXP k /\ p EXP k <= x [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,5,10,9,13;
          ?n. k <= n /\ n <= x [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k")),2,6,5,10,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,6,5,10,9,15;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),2,6,5,8;
      !x'. 1 <= x' /\ p EXP x' <= x ==> x' <= x [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),2,6,5,7;
      FINITE (1..x) /\ {k | 1 <= k /\ p EXP k <= x} SUBSET 1..x [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUBSET; FINITE_NUMSEG; IN_NUMSEG; IN_ELIM_THM]),2,6,5,16;
      ?t. FINITE t /\ {k | 1 <= k /\ p EXP k <= x} SUBSET t [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1..x")),2,6,5,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,6,5,18;
    prime p /\ num_divides p d ==> FINITE {k | 1 <= k /\ p EXP k <= x} [19]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,19;
  FINITE {p | prime p /\ num_divides p d} /\
  (!p.
       p IN {p | prime p /\ num_divides p d}
       ==> FINITE {k | 1 <= k /\ p EXP k <= x}) [20]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; LE_1]),2,3;
  !y.
      (1 <= y /\ y <= x) /\
      ~num_coprime (y,d) /\
      (?p k. 1 <= k /\ prime p /\ y = p EXP k)
      ==> (?p1 p2.
               (((prime p1 /\ num_divides p1 d) /\
                 1 <= p2 /\
                 p1 EXP p2 <= x) /\
                p1 EXP p2 = y) /\
               (!p1' p2'.
                    ((prime p1' /\ num_divides p1' d) /\
                     1 <= p2' /\
                     p1' EXP p2' <= x) /\
                    p1' EXP p2' = y
                    ==> p1' = p1 /\ p2' = p2)) [21]
  proof
    let y be num;
    ~num_coprime (y,d)
    ==> y <= x
    ==> 1 <= y
    ==> (?p k. 1 <= k /\ prime p /\ y = p EXP k)
    ==> (?p1 p2.
    (((prime p1 /\ num_divides p1 d) /\ 1 <= p2 /\ p1 EXP p2 <= x) /\
    p1 EXP p2 = y) /\
    (!p1' p2'.
        ((prime p1' /\ num_divides p1' d) /\
         1 <= p2' /\
         p1' EXP p2' <= x) /\
        p1' EXP p2' = y
        ==> p1' = p1 /\ p2' = p2)) [22]
    proof
      assume ~num_coprime (y,d) [23];
      assume y <= x [24];
      assume 1 <= y [25];
      !p.
          (?k. 1 <= k /\ prime p /\ y = p EXP k)
          ==> (?p2.
                   (((prime p /\ num_divides p d) /\
                     1 <= p2 /\
                     p EXP p2 <= x) /\
                    p EXP p2 = y) /\
                   (!p1' p2'.
                        ((prime p1' /\ num_divides p1' d) /\
                         1 <= p2' /\
                         p1' EXP p2' <= x) /\
                        p1' EXP p2' = y
                        ==> p1' = p /\ p2' = p2)) [26]
      proof
        let p be num;
        !k.
            1 <= k /\ prime p /\ y = p EXP k
            ==> (((prime p /\ num_divides p d) /\
                  1 <= k /\
                  p EXP k <= x) /\
                 p EXP k = y) /\
                (!p1' p2'.
                     ((prime p1' /\ num_divides p1' d) /\
                      1 <= p2' /\
                      p1' EXP p2' <= x) /\
                     p1' EXP p2' = y
                     ==> p1' = p /\ p2' = k) [27]
        proof
          let k be num;
          y = p EXP k
          ==> prime p
          ==> 1 <= k
          ==> (((prime p /\ num_divides p d) /\ 1 <= k /\ p EXP k <= x) /\
               p EXP k = y) /\
              (!p1' p2'.
                   ((prime p1' /\ num_divides p1' d) /\
                    1 <= p2' /\
                    p1' EXP p2' <= x) /\
                   p1' EXP p2' = y
                   ==> p1' = p /\ p2' = k) [28]
          proof
            assume y = p EXP k [29];
            assume prime p [30];
            assume 1 <= k [31];
            prime p
            ==> 1 <= k
            ==> ~num_coprime (p EXP k,d)
            ==> p EXP k <= x
            ==> 1 <= p EXP k
            ==> (((prime p /\ num_divides p d) /\
                  1 <= k /\
                  p EXP k <= x) /\
                 p EXP k = p EXP k) /\
                (!p1' p2'.
                     ((prime p1' /\ num_divides p1' d) /\
                      1 <= p2' /\
                      p1' EXP p2' <= x) /\
                     p1' EXP p2' = p EXP k
                     ==> p1' = p /\ p2' = k) [32]
            proof
              assume prime p [33];
              assume 1 <= k [34];
              assume ~num_coprime (p EXP k,d) [35];
              assume p EXP k <= x [36];
              assume 1 <= p EXP k [37];
              num_divides p d
              ==> (!p1' p2'.
                       ((prime p1' /\ num_divides p1' d) /\
                        1 <= p2' /\
                        p1' EXP p2' <= x) /\
                       p1' EXP p2' = p EXP k
                       ==> p1' = p /\ p2' = k) [38]
              proof
                assume num_divides p d [39];
                !q j.
                    ((prime q /\ num_divides q d) /\
                     1 <= j /\
                     q EXP j <= x) /\
                    q EXP j = p EXP k
                    ==> q = p /\ j = k [40]
                proof
                  let q j be num;
                  q EXP j <= x
                  ==> 1 <= j
                  ==> num_divides q d
                  ==> prime q
                  ==> q EXP j = p EXP k
                  ==> q = p /\ j = k [41]
                  proof
                    assume q EXP j <= x [42];
                    assume 1 <= j [43];
                    assume num_divides q d [44];
                    assume prime q [45];
                    j = 0 /\ k = 0 \/ q = p /\ j = k ==> q = p /\ j = k [46]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),2,37,36,34,33,39,45,44,43,42;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EQ_PRIME_EXP]),2,37,36,34,33,39,45,44,43,42,46;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),2,37,36,34,33,39,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "q:num"; parse_term "j:num"]),2,37,36,34,33,39,40;
              ~num_coprime (p EXP k,d)
              ==> (((prime p /\ num_divides p d) /\
                    1 <= k /\
                    p EXP k <= x) /\
                   p EXP k = p EXP k) /\
                  (!p1' p2'.
                       ((prime p1' /\ num_divides p1' d) /\
                        1 <= p2' /\
                        p1' EXP p2' <= x) /\
                       p1' EXP p2' = p EXP k
                       ==> p1' = p /\ p2' = k) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_PRIMEPOW; LE_1]),2,37,36,34,33,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(coprime(p EXP k,d))")),2,37,36,35,34,33,47;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),2,25,24,23,31,30,29,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),2,25,24,23,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,25,24,23,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,25,24,23,26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),2,22;
  !p k.
      (prime p /\ num_divides p d) /\ 1 <= k /\ p EXP k <= x
      ==> ((1 <= p EXP k /\ p EXP k <= x) /\
           ~num_coprime (p EXP k,d) /\
           (?p' k'. 1 <= k' /\ prime p' /\ p EXP k = p' EXP k')) /\
          real_abs
          (real_div
           (log
           (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))))
          (real_of_num (p EXP k))) =
          real_div (log (real_of_num p)) (real_pow (real_of_num p) k) [48]
  proof
    let p k be num;
    p EXP k <= x ==> 1 <= k ==> num_divides p d ==> prime p ==> 1 <= p EXP k [49]
    proof
      assume p EXP k <= x [50];
      assume 1 <= k [51];
      assume num_divides p d [52];
      assume prime p [53];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [EXP_EQ_0; LE_1; PRIME_0]),2,53,52,51,50;
    p EXP k <= x
    ==> 1 <= k
    ==> num_divides p d
    ==> prime p
    ==> (?p' k'. 1 <= k' /\ prime p' /\ p EXP k = p' EXP k') [54]
    proof
      assume p EXP k <= x [55];
      assume 1 <= k [56];
      assume num_divides p d [57];
      assume prime p [58];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,58,57,56,55;
    p EXP k <= x
    ==> 1 <= k
    ==> num_divides p d
    ==> prime p
    ==> real_abs
    (real_div (log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))))
    (real_of_num (p EXP k))) =
    real_div (log (real_of_num p)) (real_pow (real_of_num p) k) [59]
    proof
      assume p EXP k <= x [60];
      assume 1 <= k [61];
      assume num_divides p d [62];
      assume prime p [63];
      !q. (\p'. prime p' /\ num_divides p' (p EXP k)) q = q = p [64]
      proof
        let q be num;
        prime q /\ num_divides q (p EXP k) ==> q = p [65]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVEXP; DIVIDES_PRIME_PRIME]),2,63,62,61,60;
        k = SUC (k - 1) [66]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),2,63,62,61,60;
        num_divides p (p EXP SUC (k - 1)) [67]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SIMP_TAC [EXP; DIVIDES_RMUL; DIVIDES_REFL]),2,63,62,61,60;
        num_divides p (p EXP k) [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "k = SUC(k - 1)") SUBST1_TAC),2,63,62,61,60,66,67;
        prime p /\ num_divides p (p EXP k) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,63,62,61,60,68;
        q = p ==> prime q /\ num_divides q (p EXP k) [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),2,63,62,61,60,69;
        (prime q /\ num_divides q (p EXP k)) = q = p [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),2,63,62,61,60,65,70;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),2,63,62,61,60,71;
      !y. (\p'. prime p' /\ num_divides p' (p EXP k)) y = y = p [72]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num"))),2,63,62,61,60,64;
      (@p'. prime p' /\ num_divides p' (p EXP k)) = p [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),2,63,62,61,60,72;
      (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))) =
      (real_of_num p) [74]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,63,62,61,60,73;
      log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))) =
      log (real_of_num p) [75]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,63,62,61,60,74;
      real_le (real_of_num 0) (log (real_of_num p)) /\
      log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))) =
      log (real_of_num p) [76]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LOG_POS; REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1]),2,63,62,61,60,75;
      real_abs
      (log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))) =
      log (real_of_num p) [77]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= y /\\ x = y ==> abs x = y"))),2,63,62,61,60,76;
      real_div
      (real_abs
      (log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))))) =
      real_div (log (real_of_num p)) [78]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,63,62,61,60,77;
      real_div
      (real_abs
      (log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))))
      (real_pow (real_of_num p) k) =
      real_div (log (real_of_num p)) (real_pow (real_of_num p) k) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_THM_TAC),2,63,62,61,60,78;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_POW; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NUM]),2,63,62,61,60,79;
    (prime p /\ num_divides p d) /\ 1 <= k /\ p EXP k <= x
    ==> (1 <= p EXP k /\ (?p' k'. 1 <= k' /\ prime p' /\ p EXP k = p' EXP k')) /\
    real_abs
    (real_div (log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))))
    (real_of_num (p EXP k))) =
    real_div (log (real_of_num p)) (real_pow (real_of_num p) k) [80]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),2,49,54,59;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ONCE_REWRITE_RULE [COPRIME_SYM] COPRIME_PRIMEPOW; LE_1]),2,80;
  !p1 p2.
      (prime p1 /\ num_divides p1 d) /\ 1 <= p2 /\ p1 EXP p2 <= x
      ==> ((1 <= p1 EXP p2 /\ p1 EXP p2 <= x) /\
           ~num_coprime (p1 EXP p2,d) /\
           (?p k. 1 <= k /\ prime p /\ p1 EXP p2 = p EXP k)) /\
          real_abs
          (real_div
           (log
           (real_of_num (@p. prime p /\ num_divides p (p1 EXP p2))))
          (real_of_num (p1 EXP p2))) =
          real_div (log (real_of_num p1))
          (real_pow (real_of_num p1) p2) [81]
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "k:num"]),2,48;
  (!y.
       (1 <= y /\ y <= x) /\
       ~num_coprime (y,d) /\
       (?p k. 1 <= k /\ prime p /\ y = p EXP k)
       ==> (?p1 p2.
                (((prime p1 /\ num_divides p1 d) /\
                  1 <= p2 /\
                  p1 EXP p2 <= x) /\
                 p1 EXP p2 = y) /\
                (!p1' p2'.
                     ((prime p1' /\ num_divides p1' d) /\
                      1 <= p2' /\
                      p1' EXP p2' <= x) /\
                     p1' EXP p2' = y
                     ==> p1' = p1 /\ p2' = p2))) /\
  (!p1 p2.
       (prime p1 /\ num_divides p1 d) /\ 1 <= p2 /\ p1 EXP p2 <= x
       ==> ((1 <= p1 EXP p2 /\ p1 EXP p2 <= x) /\
            ~num_coprime (p1 EXP p2,d) /\
            (?p k. 1 <= k /\ prime p /\ p1 EXP p2 = p EXP k)) /\
           real_abs
           (real_div
            (log
            (real_of_num (@p. prime p /\ num_divides p (p1 EXP p2))))
           (real_of_num (p1 EXP p2))) =
           real_div (log (real_of_num p1))
           (real_pow (real_of_num p1) p2)) [82]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,21,81;
  (!y.
       y IN
       {a | a IN 1..x /\
            ~num_coprime (a,d) /\
            (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
       ==> (?p1 p2.
                ((p1 IN {p | prime p /\ num_divides p d} /\
                  p2 IN {k | 1 <= k /\ p1 EXP k <= x}) /\
                 p1 EXP p2 = y) /\
                (!p1' p2'.
                     (p1' IN {p | prime p /\ num_divides p d} /\
                      p2' IN {k | 1 <= k /\ p1' EXP k <= x}) /\
                     p1' EXP p2' = y
                     ==> p1',p2' = p1,p2))) /\
  (!p1 p2.
       p1 IN {p | prime p /\ num_divides p d} /\
       p2 IN {k | 1 <= k /\ p1 EXP k <= x}
       ==> p1 EXP p2 IN
           {a | a IN 1..x /\
                ~num_coprime (a,d) /\
                (?p k. 1 <= k /\ prime p /\ a = p EXP k)} /\
           real_abs
           (real_div
            (log
            (real_of_num (@p. prime p /\ num_divides p (p1 EXP p2))))
           (real_of_num (p1 EXP p2))) =
           real_div (log (real_of_num p1))
           (real_pow (real_of_num p1) p2)) [83]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_NUMSEG; PAIR_EQ]),2,82;
  (!y.
       y IN
       {a | a IN 1..x /\
            ~num_coprime (a,d) /\
            (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
       ==> (?p1 p2.
                (p1,p2 IN
                 {p,j | p IN {p | prime p /\ num_divides p d} /\
                        j IN {k | 1 <= k /\ p EXP k <= x}} /\
                 p1 EXP p2 = y) /\
                (!p1' p2'.
                     p1',p2' IN
                     {p,j | p IN {p | prime p /\ num_divides p d} /\
                            j IN {k | 1 <= k /\ p EXP k <= x}} /\
                     p1' EXP p2' = y
                     ==> p1',p2' = p1,p2))) /\
  (!p1 p2.
       p1,p2 IN
       {p,j | p IN {p | prime p /\ num_divides p d} /\
              j IN {k | 1 <= k /\ p EXP k <= x}}
       ==> p1 EXP p2 IN
           {a | a IN 1..x /\
                ~num_coprime (a,d) /\
                (?p k. 1 <= k /\ prime p /\ a = p EXP k)} /\
           real_abs
           (real_div
            (log
            (real_of_num (@p. prime p /\ num_divides p (p1 EXP p2))))
           (real_of_num (p1 EXP p2))) =
           real_div (log (real_of_num p1))
           (real_pow (real_of_num p1) p2)) [84]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_PAIR_THM]),2,83;
  (!y.
       y IN
       {a | a IN 1..x /\
            ~num_coprime (a,d) /\
            (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
       ==> (?!x'.
                x' IN
                {p,j | p IN {p | prime p /\ num_divides p d} /\
                       j IN {k | 1 <= k /\ p EXP k <= x}} /\
                (\(p,k). p EXP k) x' = y)) /\
  (!x'.
       x' IN
       {p,j | p IN {p | prime p /\ num_divides p d} /\
              j IN {k | 1 <= k /\ p EXP k <= x}}
       ==> (\(p,k). p EXP k) x' IN
           {a | a IN 1..x /\
                ~num_coprime (a,d) /\
                (?p k. 1 <= k /\ prime p /\ a = p EXP k)} /\
           (\x'.
                real_abs
                (real_div
                 (log (real_of_num (@p. prime p /\ num_divides p x')))
                (real_of_num x')))
           ((\(p,k). p EXP k) x') =
           (\(p,j).
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) j))
           x') [85]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_UNIQUE; EXISTS_PAIR_THM; FORALL_PAIR_THM])),2,84;
  ?h.
      (!y.
           y IN
           {a | a IN 1..x /\
                ~num_coprime (a,d) /\
                (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
           ==> (?!x'.
                    x' IN
                    {p,j | p IN {p | prime p /\ num_divides p d} /\
                           j IN {k | 1 <= k /\ p EXP k <= x}} /\
                    h x' = y)) /\
      (!x'.
           x' IN
           {p,j | p IN {p | prime p /\ num_divides p d} /\
                  j IN {k | 1 <= k /\ p EXP k <= x}}
           ==> h x' IN
               {a | a IN 1..x /\
                    ~num_coprime (a,d) /\
                    (?p k. 1 <= k /\ prime p /\ a = p EXP k)} /\
               (\x'.
                    real_abs
                    (real_div
                     (log
                     (real_of_num (@p. prime p /\ num_divides p x')))
                    (real_of_num x')))
               (h x') =
               (\(p,j).
                    real_div (log (real_of_num p))
                    (real_pow (real_of_num p) j))
               x') [86]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\(p,k). p EXP k"))),2,85;
  sum
  {p,j | p IN {p | prime p /\ num_divides p d} /\
         j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j)) =
  sum
  {a | a IN 1..x /\
       ~num_coprime (a,d) /\
       (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
  (\x'.
       real_abs
       (real_div (log (real_of_num (@p. prime p /\ num_divides p x')))
       (real_of_num x'))) [87]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_EQ_GENERAL),2,86;
  sum
  {a | a IN 1..x /\
       ~num_coprime (a,d) /\
       (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
  (\x'.
       real_abs
       (real_div (log (real_of_num (@p. prime p /\ num_divides p x')))
       (real_of_num x'))) =
  sum
  {p,j | p IN {p | prime p /\ num_divides p d} /\
         j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j)) [88]
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SYM_CONV),2,87;
  real_le
  (sum
   {a | a IN 1..x /\
        ~num_coprime (a,d) /\
        (?p k. 1 <= k /\ prime p /\ a = p EXP k)}
  (\x'.
       real_abs
       (real_div (log (real_of_num (@p. prime p /\ num_divides p x')))
       (real_of_num x'))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [89]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_EQ_IMP_LE),2,88;
  real_le
  (sum (1..x)
  (\a.
       if ~num_coprime (a,d) /\
          (?p k. 1 <= k /\ prime p /\ a = p EXP k)
       then real_abs
            (real_mul
             (log (real_of_num (@p. prime p /\ num_divides p a)))
            (real_inv (real_of_num a)))
       else (real_of_num 0)))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j).
       real_mul (log (real_of_num p))
       (real_inv (real_pow (real_of_num p) j)))) [90]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM real_div; GSYM SUM_RESTRICT_SET; FINITE_NUMSEG]),2,89;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then (real_of_num 0)
       else if ?p k. 1 <= k /\ prime p /\ a = p EXP k
            then real_abs
                 (real_mul
                  (log (real_of_num (@p. prime p /\ num_divides p a)))
                 (real_inv (real_of_num a)))
            else (real_of_num 0)))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j).
       real_mul (log (real_of_num p))
       (real_inv (real_pow (real_of_num p) j)))) [91]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT
     (parse_term
        "(if a then &0 else if b then x else &0) =\n                      (if ~a /\\ b then x else &0)")]),2,90;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then (real_of_num 0)
       else if ?p k. 1 <= k /\ prime p /\ a = p EXP k
            then real_abs
                 (real_div
                  (log (real_of_num (@p. prime p /\ num_divides p a)))
                 (real_of_num a))
            else real_abs (real_div (real_of_num 0) (real_of_num a))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [92]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_ABS_NUM]),2,91;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then (real_of_num 0)
       else real_abs
            (if ?p k. 1 <= k /\ prime p /\ a = p EXP k
             then real_div
                  (log (real_of_num (@p. prime p /\ num_divides p a)))
                  (real_of_num a)
             else real_div (real_of_num 0) (real_of_num a))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [93]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RAND]),2,92;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then (real_of_num 0)
       else real_abs
            ((if ?p k. 1 <= k /\ prime p /\ a = p EXP k
              then real_div
                   (log (real_of_num (@p. prime p /\ num_divides p a)))
              else real_div (real_of_num 0))
            (real_of_num a))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [94]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),2,93;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then (real_of_num 0)
       else real_abs (real_div (mangoldt a) (real_of_num a))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [95]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [mangoldt; COND_RAND]),2,94;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then real_mul (real_of_num 0)
            (real_abs (real_div (mangoldt a) (real_of_num a)))
       else real_mul (real_of_num 1)
            (real_abs (real_div (mangoldt a) (real_of_num a)))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [96]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_LID]),2,95;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then real_mul (vector_norm (Cx (real_of_num 0)))
            (real_abs (real_div (mangoldt a) (real_of_num a)))
       else real_mul (vector_norm (vector_neg (Cx (real_of_num 1))))
            (real_abs (real_div (mangoldt a) (real_of_num a)))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [97]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_NORM_CX; NORM_NEG; REAL_ABS_NUM]),2,96;
  real_le
  (sum (1..x)
  (\a.
       if num_coprime (a,d)
       then real_mul
            (vector_norm
            (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 1))))
            (real_abs (real_div (mangoldt a) (real_of_num a)))
       else real_mul
            (vector_norm
            (vector_sub (Cx (real_of_num 0)) (Cx (real_of_num 1))))
            (real_abs (real_div (mangoldt a) (real_of_num a)))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [98]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COMPLEX_SUB_REFL; COMPLEX_SUB_LZERO]),2,97;
  real_le
  (sum (1..x)
  (\a.
       real_mul
       (vector_norm (vector_sub (chi_0 d a) (Cx (real_of_num 1))))
       (real_abs (real_div (mangoldt a) (real_of_num a)))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j). real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [99]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [chi_0; COND_RAND; COND_RATOR]),2,98;
  FINITE (1..x) /\
  real_le
  (sum (1..x)
  (\a.
       vector_norm
       ((\n.
             complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
             (Cx (real_div (mangoldt n) (real_of_num n))))
       a)))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j).
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))
       j)) [100]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_NUMSEG; COMPLEX_NORM_MUL; COMPLEX_NORM_CX])),2,99;
  real_le
  (vector_norm
  (vsum (1..x)
  (\n.
       complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
       (Cx (real_div (mangoldt n) (real_of_num n))))))
  (sum
   {p,j | p IN {p | prime p /\ num_divides p d} /\
          j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j).
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))
       j)) [101]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC VSUM_NORM_TRIANGLE)),2,100;
  sum {p | prime p /\ num_divides p d}
  (\p.
       sum {k | 1 <= k /\ p EXP k <= x}
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))) =
  sum
  {p,j | p IN {p | prime p /\ num_divides p d} /\
         j IN {k | 1 <= k /\ p EXP k <= x}}
  (\(p,j).
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))
       j)
  ==> real_le
      (vector_norm
      (vsum (1..x)
      (\n.
           complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
           (Cx (real_div (mangoldt n) (real_of_num n))))))
      (sum {p | prime p /\ num_divides p d}
      (\p.
           sum {k | 1 <= k /\ p EXP k <= x}
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k)))) [102]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC)),2,101;
  (FINITE {p | prime p /\ num_divides p d} /\
   (!p.
        p IN {p | prime p /\ num_divides p d}
        ==> FINITE {k | 1 <= k /\ p EXP k <= x})
   ==> sum {p | prime p /\ num_divides p d}
       (\p.
            sum {k | 1 <= k /\ p EXP k <= x}
            (\k.
                 real_div (log (real_of_num p))
                 (real_pow (real_of_num p) k))) =
       sum
       {p,j | p IN {p | prime p /\ num_divides p d} /\
              j IN {k | 1 <= k /\ p EXP k <= x}}
       (\(p,j).
            (\k.
                 real_div (log (real_of_num p))
                 (real_pow (real_of_num p) k))
            j))
  ==> real_le
      (vector_norm
      (vsum (1..x)
      (\n.
           complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
           (Cx (real_div (mangoldt n) (real_of_num n))))))
      (sum {p | prime p /\ num_divides p d}
      (\p.
           sum {k | 1 <= k /\ p EXP k <= x}
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k)))) [103]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC)),2,20,102;
  real_le
  (vector_norm
  (vsum (1..x)
  (\n.
       complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
       (Cx (real_div (mangoldt n) (real_of_num n))))))
  (sum {p | prime p /\ num_divides p d}
  (\p.
       sum {k | 1 <= k /\ p EXP k <= x}
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k)))) [104] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) SUM_SUM_PRODUCT)) rand)
     snd)),2,103;
  !p.
      p IN {p | prime p /\ num_divides p d}
      ==> real_le
          (sum {k | 1 <= k /\ p EXP k <= x}
          (\k.
               real_div (log (real_of_num p))
               (real_pow (real_of_num p) k)))
          (log (real_of_num p)) [105]
  proof
    let p be num;
    num_divides p d
    ==> prime p
    ==> real_le
    (sum {k | 1 <= k /\ p EXP k <= x}
    (\k. real_div (log (real_of_num p)) (real_pow (real_of_num p) k)))
    (log (real_of_num p)) [106]
    proof
      assume num_divides p d [107];
      assume prime p [108];
      2 <= p /\ 1 <= p /\ 1 < p [109]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [PRIME_GE_2; ARITH_RULE (parse_term "2 <= p ==> 1 < p /\\ 1 <= p")]),2,108,107;
      2 <= p /\ 1 <= p /\ 1 < p
      ==> real_le
          (sum {k | 1 <= k /\ p EXP k <= x}
          (\k.
               real_div (log (real_of_num p))
               (real_pow (real_of_num p) k)))
          (log (real_of_num p)) [110]
      proof
        assume 2 <= p /\ 1 <= p /\ 1 < p [111];
        !k. 1 <= k /\ p EXP k <= x ==> k <= x [112]
        proof
          let k be num;
          p EXP k <= x ==> 1 <= k ==> k <= x [113]
          proof
            assume p EXP k <= x [114];
            assume 1 <= k [115];
            k <= 2 EXP k /\ 2 EXP k <= p EXP k [116]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_POW2_REFL; LT_IMP_LE; EXP_MONO_LE]),2,108,107,111,115,114;
            ?n. k <= n /\ n <= p EXP k [117]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP k")),2,108,107,111,115,114,116;
            k <= p EXP k [118]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,108,107,111,115,114,117;
            k <= p EXP k /\ p EXP k <= x [119]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,108,107,111,115,114,118;
            ?n. k <= n /\ n <= x [120]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k")),2,108,107,111,115,114,119;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,108,107,111,115,114,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),2,108,107,111,113;
        !x'. 1 <= x' /\ p EXP x' <= x ==> x' <= x [121]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),2,108,107,111,112;
        {k | 1 <= k /\ p EXP k <= x} SUBSET 1..x /\
        (!x'.
             x' IN (1..x) DIFF {k | 1 <= k /\ p EXP k <= x}
             ==> real_le (real_of_num 0)
                 (real_div (log (real_of_num p))
                 (real_pow (real_of_num p) x'))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_DIFF;
  IN_NUMSEG;
  IN_ELIM_THM;
  SUBSET;
  REAL_POW_LE;
  REAL_POS;
  REAL_LE_DIV;
  LOG_POS;
  REAL_OF_NUM_LE;
  PRIME_GE_2;
  ARITH_RULE (parse_term "2 <= p ==> 1 <= p")]),2,108,107,111,121;
        FINITE (1..x) /\
        {k | 1 <= k /\ p EXP k <= x} SUBSET 1..x /\
        (!x'.
             x' IN (1..x) DIFF {k | 1 <= k /\ p EXP k <= x}
             ==> real_le (real_of_num 0)
                 ((\k.
                       real_div (log (real_of_num p))
                       (real_pow (real_of_num p) k))
                 x')) [123]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG])),2,108,107,111,122;
        real_le
        (sum {k | 1 <= k /\ p EXP k <= x}
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k)))
        (sum (1..x)
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k))) [124]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET_SIMPLE),2,108,107,111,123;
        x < 1 ==> real_le (real_of_num 0) (real_of_num 1) [125]
        proof
          assume x < 1 [126];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),2,108,107,111,126;
        ~(x < 1)
        ==> real_le
            (if p = 1
             then (real_of_num ((x + 1) - 1))
             else real_div
                  (real_sub (real_pow (real_inv (real_of_num p)) 1)
                  (real_pow (real_inv (real_of_num p)) (SUC x)))
                  (real_sub (real_of_num 1) (real_inv (real_of_num p))))
            (real_of_num 1) [127]
        proof
          assume ~(x < 1) [128];
          p = 1 ==> real_le (real_of_num ((x + 1) - 1)) (real_of_num 1) [129]
          proof
            assume p = 1 [130];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),2,108,107,111,128,130;
          ~(p = 1)
          ==> real_le
              (real_div
               (real_sub
                (real_pow (real_div (real_of_num 1) (real_of_num p)) 1)
               (real_pow (real_div (real_of_num 1) (real_of_num p))
               (SUC x)))
              (real_sub (real_of_num 1)
              (real_div (real_of_num 1) (real_of_num p))))
              (real_of_num 1) [131]
          proof
            assume ~(p = 1) [132];
            real_le (real_div (real_of_num 2) (real_of_num p))
            (real_of_num 1) [133]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT; REAL_OF_NUM_LE; LE_1]),2,108,107,111,128,132;
            real_le
            (real_mul (real_of_num 2) (real_inv (real_of_num p)))
            (real_of_num 1) [134]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),2,108,107,111,128,132,133;
            real_le
            (real_mul (real_of_num 2)
            (real_div (real_of_num 1) (real_of_num p)))
            (real_of_num 1) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),2,108,107,111,128,132,134;
            real_le (real_of_num 0)
            (real_mul (real_div (real_of_num 1) (real_of_num p))
            (real_pow (real_div (real_of_num 1) (real_of_num p)) x)) /\
            real_le
            (real_mul (real_of_num 2)
            (real_div (real_of_num 1) (real_of_num p)))
            (real_of_num 1) [136]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_POS; REAL_LE_MUL]),2,108,107,111,128,132,135;
            real_le
            (real_sub
             (real_pow (real_div (real_of_num 1) (real_of_num p)) 1)
            (real_mul (real_div (real_of_num 1) (real_of_num p))
            (real_pow (real_div (real_of_num 1) (real_of_num p)) x)))
            (real_sub (real_of_num 1)
            (real_div (real_of_num 1) (real_of_num p))) [137]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= x * y /\\ &2 * x <= &1\n                                ==> x pow 1 - x * y <= &1 - x"))),2,108,107,111,128,132,136;
            real_le
            (real_sub
             (real_pow (real_div (real_of_num 1) (real_of_num p)) 1)
            (real_pow (real_div (real_of_num 1) (real_of_num p))
            (SUC x)))
            (real_sub (real_of_num 1)
            (real_div (real_of_num 1) (real_of_num p))) [138]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_pow]),2,108,107,111,128,132,137;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LDIV_EQ;
  REAL_SUB_LT;
  REAL_LT_LDIV_EQ;
  REAL_MUL_LID;
  REAL_OF_NUM_LT;
  LE_1]),2,108,107,111,128,132,138;
          real_le
          (if p = 1
           then (real_of_num ((x + 1) - 1))
           else real_div
                (real_sub
                 (real_pow (real_div (real_of_num 1) (real_of_num p))
                 1)
                (real_pow (real_div (real_of_num 1) (real_of_num p))
                (SUC x)))
                (real_sub (real_of_num 1)
                (real_div (real_of_num 1) (real_of_num p))))
          (real_of_num 1) [139]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,108,107,111,128,129,131;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,108,107,111,128,139;
        real_le
        (if x < 1
         then (real_of_num 0)
         else if p = 1
              then (real_of_num ((x + 1) - 1))
              else real_div
                   (real_sub (real_pow (real_inv (real_of_num p)) 1)
                   (real_pow (real_inv (real_of_num p)) (SUC x)))
                   (real_sub (real_of_num 1)
                   (real_inv (real_of_num p))))
        (real_of_num 1) [140]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,108,107,111,125,127;
        real_le
        (sum (1..x) (\k. real_inv (real_pow (real_of_num p) k)))
        (real_of_num 1) [141]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [GSYM REAL_POW_INV; SUM_GP; REAL_INV_EQ_1; REAL_OF_NUM_EQ]),2,108,107,111,140;
        real_le
        (real_mul (log (real_of_num p))
        (sum (1..x) (\k. real_inv (real_pow (real_of_num p) k))))
        (real_mul (log (real_of_num p)) (real_of_num 1)) [142]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LMUL_EQ; LOG_POS_LT; REAL_OF_NUM_LT]),2,108,107,111,141;
        real_le
        (real_mul (log (real_of_num p))
        (sum (1..x) (\k. real_inv (real_pow (real_of_num p) k))))
        (log (real_of_num p)) [143]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),2,108,107,111,142;
        real_le
        (sum (1..x)
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k)))
        (log (real_of_num p)) [144]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_div; SUM_LMUL]),2,108,107,111,143;
        real_le
        (sum {k | 1 <= k /\ p EXP k <= x}
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k)))
        (sum (1..x)
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k))) /\
        real_le
        (sum (1..x)
        (\k.
             real_div (log (real_of_num p))
             (real_pow (real_of_num p) k)))
        (log (real_of_num p)) [145]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,108,107,111,124,144;
        ?y.
            real_le
            (sum {k | 1 <= k /\ p EXP k <= x}
            (\k.
                 real_div (log (real_of_num p))
                 (real_pow (real_of_num p) k)))
            y /\
            real_le y (log (real_of_num p)) [146]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(1..x) (\\k. log(&p) / &p pow k)")),2,108,107,111,145;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,108,107,111,146;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= p /\\ 1 <= p /\\ 1 < p") ASSUME_TAC),2,108,107,109,110;
    prime p /\ num_divides p d
    ==> real_le
    (sum {k | 1 <= k /\ p EXP k <= x}
    (\k. real_div (log (real_of_num p)) (real_pow (real_of_num p) k)))
    (log (real_of_num p)) [147]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,106;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,147;
  !x'.
      x' IN {p | prime p /\ num_divides p d}
      ==> real_le
          (sum {k | 1 <= k /\ x' EXP k <= x}
          (\k.
               real_div (log (real_of_num x'))
               (real_pow (real_of_num x') k)))
          (log (real_of_num x')) [148]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "p:num")),2,105;
  FINITE {p | prime p /\ num_divides p d} /\
  (!x'.
       x' IN {p | prime p /\ num_divides p d}
       ==> real_le
           ((\p.
                 sum {k | 1 <= k /\ p EXP k <= x}
                 (\k.
                      real_div (log (real_of_num p))
                      (real_pow (real_of_num p) k)))
           x')
           ((\p. log (real_of_num p)) x')) [149]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS; LE_1])),2,148;
  real_le
  (sum {p | prime p /\ num_divides p d}
  (\p.
       sum {k | 1 <= k /\ p EXP k <= x}
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))))
  (sum {p | prime p /\ num_divides p d} (\p. log (real_of_num p))) [150]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_LE),2,149;
  real_le
  (vector_norm
  (vsum (1..x)
  (\n.
       complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
       (Cx (real_div (mangoldt n) (real_of_num n))))))
  (sum {p | prime p /\ num_divides p d}
  (\p.
       sum {k | 1 <= k /\ p EXP k <= x}
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k)))) /\
  real_le
  (sum {p | prime p /\ num_divides p d}
  (\p.
       sum {k | 1 <= k /\ p EXP k <= x}
       (\k.
            real_div (log (real_of_num p)) (real_pow (real_of_num p) k))))
  (sum {p | prime p /\ num_divides p d} (\p. log (real_of_num p))) [151]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,104,150;
  ?y.
      real_le
      (vector_norm
      (vsum (1..x)
      (\n.
           complex_mul (vector_sub (chi_0 d n) (Cx (real_of_num 1)))
           (Cx (real_div (mangoldt n) (real_of_num n))))))
      y /\
      real_le y
      (sum {p | prime p /\ num_divides p d} (\p. log (real_of_num p))) [152]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "sum {p | prime p /\\ p divides d}\n                  (\\p. sum {k | 1 <= k /\\ p EXP k <= x}\n                           (\\k. log(&p) / &p pow k))")),2,151;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,152;
|miz}));;

let BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL = Miz3_inline.prove
 (`!d. 1 <= d
       ==> bounded { vsum(1..x) (\n. chi_0 d n * Cx(mangoldt n / &n)) -
                     Cx(log(&x)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1300:4:BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL:0", {miz|!d. (1 <= d
==> bounded
    {vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) - Cx (log (&x)) | 
    x IN
    (:num)})
proof
  let d be num;
  assume 1 <= d [hyp];
  exists a.
      forall x.
          norm
          (vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) -
           Cx (log (&x))) <=
          a [sufficient]
  proof
    take abs (sum {p | prime p /\ p divides d} (\p. log (&p))) +
    abs (log (&0)) +
    &21;
    let x be num;
    cases;
    suppose x = 0 [case_hyp];
      norm (--Cx (log (&0))) <=
      abs (sum {p | prime p /\ p divides d} (\p. log (&p))) +
      abs (log (&0)) +
      &21 [sufficient2] by (REWRITE_TAC [NORM_NEG; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC), hyp, case_hyp;
    qed by ASM_SIMP_TAC [VSUM_CLAUSES_NUMSEG; ARITH; VECTOR_SUB_LZERO], hyp, case_hyp, sufficient2;
    suppose ~(x = 0) [case_hyp2];
      exists s'.
          norm s' <= sum {p | prime p /\ p divides d} (\p. log (&p)) /\
          norm
          (vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) -
           s' -
           Cx (log (&x))) <=
          &21 [sufficient4]
      proof
        take vsum (1..x) (\n. (chi_0 d n - Cx (&1)) * Cx (mangoldt n / &n));
        abs (sum (1..x) (\x'. mangoldt x' / &x') - log (&x)) <= &21 [sufficient8] by MATCH_MP_TAC MERTENS_LEMMA, case_hyp2;
        norm (vsum (1..x) (\x'. Cx (mangoldt x' / &x')) - Cx (log (&x))) <= &21 [sufficient7] by SIMP_TAC [GSYM CX_SUB; VSUM_CX; FINITE_NUMSEG; COMPLEX_NORM_CX], hyp, case_hyp2, sufficient8;
        norm
        (vsum (1..x)
         (\x'.
              chi_0 d x' * Cx (mangoldt x' / &x') -
              (chi_0 d x' - Cx (&1)) * Cx (mangoldt x' / &x')) -
         Cx (log (&x))) <=
        &21 [sufficient6] by REWRITE_TAC [COMPLEX_RING `c * x - (c - Cx(&1)) * x = x`], sufficient7;
        norm
        (vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) -
         vsum (1..x) (\n. (chi_0 d n - Cx (&1)) * Cx (mangoldt n / &n)) -
         Cx (log (&x))) <=
        &21 [sufficient5] by SIMP_TAC [GSYM VSUM_SUB; FINITE_NUMSEG], hyp, case_hyp2, sufficient6;
      qed by ASM_SIMP_TAC [BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL_LEMMA], hyp, case_hyp2, sufficient5;
      norm
      (vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) - Cx (log (&x))) <=
      abs (sum {p | prime p /\ p divides d} (\p. log (&p))) + &21 [sufficient3] by MATCH_MP_TAC
        (NORM_ARITH
           `!s'. norm(s') <= p /\ norm(s - s' - l) <= &21
              ==> norm(s - l) <= abs p + &21`), sufficient4;
    qed by MATCH_MP_TAC (REAL_ARITH `x <= a + b ==> x <= a + abs y + b`), sufficient3;
  end;
qed by REWRITE_TAC [bounded; SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The arithmetic-geometric mean that we want.                               *)
(* ------------------------------------------------------------------------- *)

let SUM_OF_NUMBERS = Miz3_inline.prove
 (`!n. nsum(0..n) (\i. i) = (n * (n + 1)) DIV 2`,
  ("@binding:100/dirichlet.ml:1328:4:SUM_OF_NUMBERS:0", {miz|forall n. nsum (0..n) (\i. i) = (n * (n + 1)) DIV 2
proof
  nsum (0..0) (\i. i) = (0 * (0 + 1)) DIV 2 [base] by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume nsum (0..n) (\i. i) = (n * (n + 1)) DIV 2 [hyp];
    thus nsum (0..SUC n) (\i. i) = (SUC n * (SUC n + 1)) DIV 2 by (ASM_REWRITE_TAC [NSUM_CLAUSES_NUMSEG] THEN ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let PRODUCT_POW_NSUM = Miz3_inline.prove
 (`!s. FINITE s ==> product s (\i. z pow (f i)) = z pow (nsum s f)`,
  ("@binding:100/dirichlet.ml:1332:4:PRODUCT_POW_NSUM:0", {miz|parameter z be real;
parameter f be ?1754742->num;
forall s. FINITE s ==> product s (\i. z pow f i) = z pow nsum s f
proof
  product {} (\i. z pow f i) = z pow nsum {} f /\
  (forall x s.
       product s (\i. z pow f i) = z pow nsum s f /\
       ~(x IN s) /\
       FINITE s
       ==> product (x INSERT s) (\i. z pow f i) =
           z pow nsum (x INSERT s) f) [sufficient] by SIMP_TAC [PRODUCT_CLAUSES; NSUM_CLAUSES; real_pow; REAL_POW_ADD];
qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient;
|miz}));;

let PRODUCT_SPECIAL = Miz3_inline.prove
 (`!z i. product (0..n) (\i. z pow i) = z pow ((n * (n + 1)) DIV 2)`,
  ("@binding:100/dirichlet.ml:1337:4:PRODUCT_SPECIAL:0", {miz|parameter n be num;
!z (i:?1754757). (product (0..n) (\i. z pow i) = z pow ((n * (n + 1)) DIV 2)) by SIMP_TAC [PRODUCT_POW_NSUM; FINITE_NUMSEG; SUM_OF_NUMBERS];
|miz}));;

let AGM_SPECIAL = Miz3_inline.prove
 (`!n t. &0 <= t
         ==> (&n + &1) pow 2 * t pow n <= (sum(0..n) (\k. t pow k)) pow 2`,
  ("@binding:100/dirichlet.ml:1341:4:AGM_SPECIAL:0", {miz|forall n t.
    &0 <= t
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2
proof
  let n be num;
  let t be real;
  assume &0 <= t [hyp];
  1..n + 1 = 0 + 1..n + 1 [first] by REWRITE_TAC [ADD_CLAUSES];
  product (0 + 1..n + 1) (\k. t pow (k - 1)) <=
  (sum (0 + 1..n + 1) (\k. t pow (k - 1)) / &(n + 1)) pow (n + 1)
  ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [second]
  proof
    2 * (n * (n + 1)) DIV 2 = n * (n + 1) [first2]
    proof
      EVEN (n * (n + 1)) [first3] by (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN CONV_TAC TAUT), hyp;
      EVEN (n * (n + 1)) ==> 2 * (n * (n + 1)) DIV 2 = n * (n + 1) [second2] by SIMP_TAC [EVEN_EXISTS; LEFT_IMP_EXISTS_THM; DIV_MULT; ARITH];
    qed by SUBGOAL_THEN `EVEN(n * (n + 1))` MP_TAC, hyp, first3, second2;
    t pow (n * (n + 1)) <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow (2 * (n + 1))
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [second3]
    proof
      t pow n * (&n + &1) pow 2 <= sum (0..n) (\i. t pow i) pow 2
      ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient14] by REWRITE_TAC [REAL_MUL_AC];
      t pow n <= (sum (0..n) (\i. t pow i) / (&n + &1)) pow 2
      ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient13] by ASM_SIMP_TAC
        [REAL_POW_DIV;
        REAL_LE_RDIV_EQ;
        REAL_POW_LT;
        REAL_ARITH `&0 < &n + &1`], hyp, sufficient14;
      t pow n <=
      sum (0..n) (\i. t pow i) / &(n + 1) *
      sum (0..n) (\i. t pow i) / &(n + 1)
      ==> ((&n + &1) * (&n + &1)) * t pow n <=
          sum (0..n) (\k. t pow k) * sum (0..n) (\k. t pow k) [sufficient12] by REWRITE_TAC [GSYM REAL_POW_2; GSYM REAL_OF_NUM_ADD], sufficient13;
      (&0 <= (sum (0..n) (\i. t pow i) / &(n + 1)) pow 2
       ==> ~(n + 1 = 0)
       ==> t pow n <= (sum (0..n) (\i. t pow i) / &(n + 1)) pow 2)
      ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient11] by REWRITE_TAC [ADD_EQ_0; ARITH_EQ; REAL_POW_2; REAL_LE_SQUARE], sufficient12;
      t pow n pow (n + 1) <=
      (sum (0..n) (\i. t pow i) / &(n + 1)) pow 2 pow (n + 1)
      ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient10] by DISCH_THEN
        ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] REAL_POW_LE2_REV))), hyp, sufficient11;
    qed by REWRITE_TAC [GSYM REAL_POW_POW], sufficient10;
    t pow (2 * (n * (n + 1)) DIV 2) <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow (2 * (n + 1))
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient9] by SUBGOAL_THEN `2 * (n * (n + 1)) DIV 2 = n * (n + 1)` SUBST1_TAC, hyp, first2, second3;
    t pow ((n * (n + 1)) DIV 2 * 2) <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow ((n + 1) * 2)
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient8] by ONCE_REWRITE_TAC [MULT_SYM], sufficient9;
    t pow ((n * (n + 1)) DIV 2) pow 2 <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow (n + 1) pow 2
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient7] by REWRITE_TAC [REAL_POW_POW], sufficient8;
    (&0 <= t pow ((n * (n + 1)) DIV 2)
     ==> t pow ((n * (n + 1)) DIV 2) pow 2 <=
         (sum (0..n) (\i. t pow i) / &(n + 1)) pow (n + 1) pow 2)
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient6] by ASM_SIMP_TAC [PRODUCT_POS_LE_NUMSEG; REAL_POW_LE], hyp, sufficient7;
    (forall n'.
         &0 <= t pow ((n * (n + 1)) DIV 2)
         ==> t pow ((n * (n + 1)) DIV 2) pow n' <=
             (sum (0..n) (\i. t pow i) / &(n + 1)) pow (n + 1) pow n')
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `2`)), hyp, sufficient6;
    t pow ((n * (n + 1)) DIV 2) <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow (n + 1)
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient4] by DISCH_THEN ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] REAL_POW_LE2))), hyp, sufficient5;
    product (0..n) (\i. t pow i) <=
    (sum (0..n) (\i. t pow i) / &(n + 1)) pow (n + 1)
    ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient3] by REWRITE_TAC [PRODUCT_SPECIAL], sufficient4;
  qed by REWRITE_TAC [SUM_OFFSET; PRODUCT_OFFSET; ADD_SUB], sufficient3;
  product (1..n + 1) (\k. t pow (k - 1)) <=
  (sum (1..n + 1) (\k. t pow (k - 1)) / &(n + 1)) pow (n + 1)
  ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient2] by SUBGOAL_THEN `1..n+1 = 0+1..n+1` SUBST1_TAC, hyp, first, second;
  (1 <= n + 1 /\
   (forall i. 1 <= i /\ i <= n + 1 ==> &0 <= (\k. t pow (k - 1)) i)
   ==> product (1..n + 1) (\k. t pow (k - 1)) <=
       (sum (1..n + 1) (\k. t pow (k - 1)) / &(n + 1)) pow (n + 1))
  ==> (&n + &1) pow 2 * t pow n <= sum (0..n) (\k. t pow k) pow 2 [sufficient] by ASM_SIMP_TAC [REAL_POW_LE; ARITH_RULE `1 <= n + 1`], hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`n + 1`; `\k. (t:real) pow (k - 1)`] AGM), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The trickiest part: the nonvanishing of L-series for real character.      *)
(* Proof from Monsky's article (AMM 1993, pp. 861-2).                        *)
(* ------------------------------------------------------------------------- *)

let DIVISORSUM_PRIMEPOW = Miz3_inline.prove
 (`!f p k. prime p
           ==> sum {m | m divides (p EXP k)} c = sum(0..k) (\i. c(p EXP i))`,
  ("@binding:100/dirichlet.ml:1372:4:DIVISORSUM_PRIMEPOW:0", {miz|parameter c be num->real;
!(f:?1754958) p k. (prime p
==> sum {m | m divides p EXP k} c = sum (0..k) (\i. c (p EXP i)))
proof
  let f be ?1754958;
  let p k be num;
  assume prime p [hyp];
  forall x y.
      x IN {i | i <= k} /\
      y IN {i | i <= k} /\
      (\i. p EXP i) x = (\i. p EXP i) y
      ==> x = y [sufficient4] by (ASM_SIMP_TAC [IN_ELIM_THM; EQ_EXP; FINITE_NUMSEG_LE] THEN ASM_MESON_TAC [PRIME_0; PRIME_1]), hyp;
  sum (IMAGE (\i. p EXP i) {i | i <= k}) c =
  sum {x | x <= k} (c o (\i. p EXP i)) [sufficient3] by MATCH_MP_TAC SUM_IMAGE, sufficient4;
  sum (IMAGE (\i. p EXP i) {i | i <= k}) c =
  sum (0..k) (c o (\i. p EXP i)) [sufficient2] by REWRITE_TAC [GSYM NUMSEG_LE], sufficient3;
  sum (IMAGE (\i. p EXP i) {i | i <= k}) c = sum (0..k) (\i. c (p EXP i)) [sufficient] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM o_DEF], hyp, sufficient2;
qed by ASM_SIMP_TAC
  [DIVIDES_PRIMEPOW;
  SET_RULE `{m | ?i. P i /\ m = f i} = IMAGE f {i | P i}`], hyp, sufficient;
|miz}));;

let DIVISORVSUM_PRIMEPOW = Miz3_inline.prove
 (`!f p k. prime p
           ==> vsum {m | m divides (p EXP k)} c = vsum(0..k) (\i. c(p EXP i))`,
  ("@binding:100/dirichlet.ml:1383:4:DIVISORVSUM_PRIMEPOW:0", {miz|parameter c be num->real^?1755090;
!(f:?1755051) p k. (prime p
==> vsum {m | m divides p EXP k} c = vsum (0..k) (\i. c (p EXP i)))
proof
  let f be ?1755051;
  let p k be num;
  assume prime p [hyp];
  FINITE {i | i <= k} /\
  (forall x y.
       x IN {i | i <= k} /\
       y IN {i | i <= k} /\
       (\i. p EXP i) x = (\i. p EXP i) y
       ==> x = y) [sufficient4] by (ASM_SIMP_TAC [IN_ELIM_THM; EQ_EXP; FINITE_NUMSEG_LE] THEN ASM_MESON_TAC [PRIME_0; PRIME_1]), hyp;
  vsum (IMAGE (\i. p EXP i) {i | i <= k}) c =
  vsum {x | x <= k} (c o (\i. p EXP i)) [sufficient3] by MATCH_MP_TAC VSUM_IMAGE, sufficient4;
  vsum (IMAGE (\i. p EXP i) {i | i <= k}) c =
  vsum (0..k) (c o (\i. p EXP i)) [sufficient2] by REWRITE_TAC [GSYM NUMSEG_LE], sufficient3;
  vsum (IMAGE (\i. p EXP i) {i | i <= k}) c =
  vsum (0..k) (\i. c (p EXP i)) [sufficient] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM o_DEF], hyp, sufficient2;
qed by ASM_SIMP_TAC
  [DIVIDES_PRIMEPOW;
  SET_RULE `{m | ?i. P i /\ m = f i} = IMAGE f {i | P i}`], hyp, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_DIVISORSUM_EQ_1 = Miz3_inline.prove
 (`!d c p k. dirichlet_character d c /\ prime p /\ p divides d
             ==> vsum {m | m divides (p EXP k)} c = Cx(&1)`,
  ("@binding:100/dirichlet.ml:1394:4:DIRICHLET_CHARACTER_DIVISORSUM_EQ_1:0", {miz|forall d c p k.
    dirichlet_character d c /\ prime p /\ p divides d
    ==> vsum {m | m divides p EXP k} c = Cx (&1)
proof
  let d be num;
  let c be num->real^2;
  let p k be num;
  assume dirichlet_character d c /\ prime p /\ p divides d [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  prime p [part2] by MESON_TAC, hyp;
  p divides d [part3] by MESON_TAC, hyp;
  exists y. vsum {m | m divides p EXP k} c = y /\ y = Cx (&1) [sufficient]
  proof
    take vsum {1} c;
    thus vsum {m | m divides p EXP k} c = vsum {1} c
    proof
      now [sufficient5]
        let y i be num;
        thus (i <= k /\ y = p EXP i) /\ ~(y = 1) ==> c (p EXP i) = vec 0
        proof
          now [sufficient6]
            assume i <= k [hyp2];
            assume y = p EXP i [hyp3];
            thus ~(y = 1) ==> c (p EXP i) = vec 0
            proof
              ~(p EXP i = 1) ==> ~(coprime (d,p) \/ i = 0) [sufficient11]
              proof
                cases;
                suppose i = 0 [case_hyp];
                qed by ASM_REWRITE_TAC [EXP], case_hyp;
                suppose ~(i = 0) [case_hyp2];
                qed by (ASM_REWRITE_TAC [EXP] THEN ASM_MESON_TAC [COPRIME_SYM; PRIME_COPRIME_EQ]), part, part2, part3, hyp2, case_hyp2;
              end;
              ~(p EXP i = 1) ==> ~coprime (d,p EXP i) [sufficient10] by REWRITE_TAC [COPRIME_REXP], sufficient11;
              ~(p EXP i = 1) ==> ~coprime (p EXP i,d) [sufficient9] by ONCE_REWRITE_TAC [COPRIME_SYM], sufficient10;
              ~(p EXP i = 1) ==> c (p EXP i) = Cx (&0) [sufficient8] by FIRST_ASSUM (fun th -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]), part, part2, part3, hyp2, sufficient9;
              ~(p EXP i = 1) ==> c (p EXP i) = vec 0 [sufficient7] by REWRITE_TAC [COMPLEX_VEC_0], sufficient8;
            qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, part3, hyp2, hyp3, sufficient7;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), part, part2, part3, sufficient6;
      end;
      forall x i. (i <= k /\ x = p EXP i) /\ ~(x = 1) ==> c (p EXP i) = vec 0 [sufficient4] by MAP_EVERY X_GEN_TAC [`y:num`; `i:num`], part, part2, part3, sufficient5;
      forall x. x divides p EXP k /\ ~(x = 1) ==> c x = vec 0 [sufficient3] by ASM_SIMP_TAC [DIVIDES_PRIMEPOW; LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM], part, part2, part3, sufficient4;
      {1} SUBSET {m | m divides p EXP k} /\
      (forall x. x IN {m | m divides p EXP k} /\ ~(x IN {1}) ==> c x = vec 0) [sufficient2] by SIMP_TAC [SUBSET; IN_SING; IN_ELIM_THM; DIVIDES_1], part, part2, part3, sufficient3;
    qed by MATCH_MP_TAC VSUM_SUPERSET, sufficient2;
    thus vsum {1} c = Cx (&1) by (REWRITE_TAC [VSUM_SING] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1]), part, part2, part3;
  end;
qed by MATCH_MP_TAC EQ_TRANS, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_REAL_CASES = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ (!n. real(c n))
         ==> !n. c n = --Cx(&1) \/ c n = Cx(&0) \/ c n = Cx(&1)`,
  ("@binding:100/dirichlet.ml:1413:4:DIRICHLET_CHARACTER_REAL_CASES:0", {miz|forall d c.
    dirichlet_character d c /\ (forall n. real (c n))
    ==> (forall n. c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1))
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ (forall n. real (c n)) [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  forall n. real (c n) [part2] by MESON_TAC, hyp;
  let n be num;
  real (c n) [fact] by SPEC `n:num`, part2;
  now [sufficient4]
    let t be real;
    thus norm (Cx t) = (if coprime (d,n) then &1 else &0)
    ==> Cx t = --Cx (&1) \/ Cx t = Cx (&0) \/ Cx t = Cx (&1) by (REWRITE_TAC [COMPLEX_NORM_CX; GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC), part;
  end;
  (exists x. c n = Cx x)
  ==> norm (c n) = (if coprime (d,n) then &1 else &0)
  ==> c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1) [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `t:real` SUBST1_TAC), part, sufficient4;
  real (c n)
  ==> norm (c n) = (if coprime (d,n) then &1 else &0)
  ==> c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1) [sufficient2] by REWRITE_TAC [REAL_EXISTS], sufficient3;
  norm (c n) = (if coprime (d,n) then &1 else &0)
  ==> c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1) [sufficient] by MATCH_MP_TAC, sufficient2, fact;
qed by FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC `n:num`))
     (MATCH_MP DIRICHLET_CHARACTER_NORM)), part, part2, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_DIVISORSUM_PRIMEPOW_POS = Miz3_inline.prove
 (`!d c p k. dirichlet_character d c /\ (!n. real(c n)) /\ prime p
             ==> &0 <= Re(vsum {m | m divides (p EXP k)} c)`,
  ("@binding:100/dirichlet.ml:1422:4:DIRICHLET_CHARACTER_DIVISORSUM_PRIMEPOW_POS:0", {miz|forall d c p k.
    dirichlet_character d c /\ (forall n. real (c n)) /\ prime p
    ==> &0 <= Re (vsum {m | m divides p EXP k} c)
proof
  let d be num;
  let c be num->real^2;
  let p k be num;
  assume dirichlet_character d c /\ (forall n. real (c n)) /\ prime p [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  forall n. real (c n) [part2] by MESON_TAC, hyp;
  prime p [part3] by MESON_TAC, hyp;
  now [branch]
    assume c p = --Cx (&1) [hyp2];
    thus &0 <= sum (0..k) (\i. Re (c p pow i))
    proof
      sum (0..0) (\i. Re (--Cx (&1) pow i)) = (if EVEN 0 then &1 else &0) [base] by (REWRITE_TAC [EVEN; SUM_CLAUSES_NUMSEG] THEN ASM_REWRITE_TAC [complex_pow; RE_CX; LE_0]), part, part2, part3, hyp2;
      now [step]
        let r be num;
        assume sum (0..r) (\i. Re (--Cx (&1) pow i)) = (if EVEN r then &1 else &0) [hyp3];
        thus sum (0..SUC r) (\i. Re (--Cx (&1) pow i)) =
        (if EVEN (SUC r) then &1 else &0)
        proof
          (if EVEN r then &1 else &0) + Re (--Cx (&1) * --Cx (&1) pow r) =
          (if ~EVEN r then &1 else &0) [sufficient11]
          proof
            cases;
            suppose EVEN r [case_hyp];
              &1 + -- &1 = &0 [sufficient12] by REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3, case_hyp;
              &1 + Re (--Cx (&1) * --Cx (&1) pow r) = (if ~true then &1 else &0) [reduced] by ASM_REWRITE_TAC
                [COMPLEX_POW_NEG;
                COMPLEX_POW_ONE;
                COMPLEX_MUL_LNEG;
                COMPLEX_MUL_RNEG;
                COMPLEX_NEG_NEG;
                COMPLEX_MUL_LID;
                RE_NEG;
                RE_CX], part, part2, part3, hyp2, hyp3, case_hyp, sufficient12;
            qed by REWRITE_TAC, case_hyp, reduced;
            suppose ~EVEN r [case_hyp2];
              &0 + &1 = &1 [sufficient13] by REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3, case_hyp2;
              &0 + Re (--Cx (&1) * --Cx (&1) pow r) = (if ~false then &1 else &0) [reduced2] by ASM_REWRITE_TAC
                [COMPLEX_POW_NEG;
                COMPLEX_POW_ONE;
                COMPLEX_MUL_LNEG;
                COMPLEX_MUL_RNEG;
                COMPLEX_NEG_NEG;
                COMPLEX_MUL_LID;
                RE_NEG;
                RE_CX], part, part2, part3, hyp2, hyp3, case_hyp2, sufficient13;
            qed by REWRITE_TAC, case_hyp2, reduced2;
          end;
          (if 0 <= SUC r
           then sum (0..r) (\i. Re (--Cx (&1) pow i)) + Re (--Cx (&1) pow SUC r)
           else sum (0..r) (\i. Re (--Cx (&1) pow i))) =
          (if ~EVEN r then &1 else &0) [sufficient10] by ASM_REWRITE_TAC [complex_pow; RE_CX; LE_0], part, part2, part3, hyp2, hyp3, sufficient11;
        qed by REWRITE_TAC [EVEN; SUM_CLAUSES_NUMSEG], sufficient10;
      end;
      forall r.
          sum (0..r) (\i. Re (--Cx (&1) pow i)) = (if EVEN r then &1 else &0) [sufficient9] by INDUCT_TAC, base, step;
      sum (0..k) (\i. Re (--Cx (&1) pow i)) = (if EVEN k then &1 else &0) [sufficient8] by SPEC_TAC (`k:num`, `r:num`), part, part2, part3, hyp2, sufficient9;
      &0 <= sum (0..k) (\i. Re (--Cx (&1) pow i)) [sufficient7] by MATCH_MP_TAC
        (REAL_ARITH `(s = if EVEN k then &1 else &0) ==> &0 <= s`), sufficient8;
    qed by ASM_SIMP_TAC [GSYM CX_POW; RE_CX; SUM_POS_LE_NUMSEG; REAL_POW_LE; REAL_POS], part, part2, part3, hyp2, sufficient7;
  end;
  now [branch2]
    assume c p = Cx (&0) [hyp4];
    thus &0 <= sum (0..k) (\i. Re (c p pow i)) by ASM_SIMP_TAC [GSYM CX_POW; RE_CX; SUM_POS_LE_NUMSEG; REAL_POW_LE; REAL_POS], hyp4;
  end;
  now [branch3]
    assume c p = Cx (&1) [hyp5];
    thus &0 <= sum (0..k) (\i. Re (c p pow i)) by ASM_SIMP_TAC [GSYM CX_POW; RE_CX; SUM_POS_LE_NUMSEG; REAL_POW_LE; REAL_POS], hyp5;
  end;
  c p = --Cx (&1) \/ c p = Cx (&0) \/ c p = Cx (&1)
  ==> &0 <= sum (0..k) (\i. Re (c p pow i)) [sufficient6] by STRIP_TAC, part, part2, part3, branch, branch2, branch3;
  (forall n. c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1))
  ==> &0 <= sum (0..k) (\i. Re (c p pow i)) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `p:num`)), part, part2, part3, sufficient6;
  (dirichlet_character d c /\ (forall n. real (c n))
   ==> (forall n. c n = --Cx (&1) \/ c n = Cx (&0) \/ c n = Cx (&1)))
  ==> &0 <= sum (0..k) (\i. Re (c p pow i)) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, sufficient5;
  &0 <= sum (0..k) (\i. Re (c p pow i)) [sufficient3] by MP_TAC
    (SPECL [`d:num`; `c:num->complex`]
       DIRICHLET_CHARACTER_REAL_CASES), part, part2, part3, sufficient4;
  &0 <= sum (0..k) (\i. Re (c (p EXP i))) [sufficient2] by FIRST_ASSUM (fun th -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_POW th]), part, part2, part3, sufficient3;
  &0 <= sum {m | m divides p EXP k} (\x. Re (c x)) [sufficient] by ASM_SIMP_TAC [DIVISORSUM_PRIMEPOW], part, part2, part3, sufficient2;
qed by ASM_SIMP_TAC [RE_VSUM; FINITE_DIVISORS; EXP_EQ_0; PRIME_IMP_NZ], part, part2, part3, sufficient;
|miz}));;

let DIRICHLET_CHARACTER_DIVISORSUM_POS = Miz3_inline.prove
 (`!d c n. dirichlet_character d c /\ (!n. real(c n)) /\ ~(n = 0)
           ==> &0 <= Re(vsum {m | m divides n} c)`,
  ("@binding:100/dirichlet.ml:1442:4:DIRICHLET_CHARACTER_DIVISORSUM_POS:0", {miz|forall d c n.
    dirichlet_character d c /\ (forall n. real (c n)) /\ ~(n = 0)
    ==> &0 <= Re (vsum {m | m divides n} c)
proof
  let d be num;
  let c be num->real^2;
  let n be num;
  assume dirichlet_character d c /\ (forall n. real (c n)) /\ ~(n = 0) [hyp];
  dirichlet_character d c [part] by MESON_TAC, hyp;
  forall n. real (c n) [part2] by MESON_TAC, hyp;
  ~(n = 0) [part3] by MESON_TAC, hyp;
  now [first]
    assume n = 1 [hyp2];
    thus &0 <= Re (vsum {m | m divides n} c) by (ASM_SIMP_TAC [DIVIDES_ONE; SING_GSPEC; VSUM_SING] THEN ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1; RE_CX; REAL_POS]), part, part2, hyp2;
  end;
  now [second]
    assume 1 < n [hyp3];
    thus &0 <= Re (vsum {m | m divides n} c)
    proof
      (forall a b.
           1 < a /\
           1 < b /\
           coprime (a,b) /\
           &0 <= Re (vsum {m | m divides a} c) /\
           &0 <= Re (vsum {m | m divides b} c)
           ==> &0 <= Re (vsum {m | m divides a * b} c)) /\
      (forall p k.
           prime p /\ ~(k = 0) ==> &0 <= Re (vsum {m | m divides p EXP k} c)) [sufficient3]
      proof
        thus forall a b.
            1 < a /\
            1 < b /\
            coprime (a,b) /\
            &0 <= Re (vsum {m | m divides a} c) /\
            &0 <= Re (vsum {m | m divides b} c)
            ==> &0 <= Re (vsum {m | m divides a * b} c)
        proof
          let a b be num;
          assume 1 < a /\
          1 < b /\
          coprime (a,b) /\
          &0 <= Re (vsum {m | m divides a} c) /\
          &0 <= Re (vsum {m | m divides b} c) [hyp4];
          1 < a [part4] by MESON_TAC, hyp4;
          1 < b [part5] by MESON_TAC, hyp4;
          coprime (a,b) [part6] by MESON_TAC, hyp4;
          &0 <= Re (vsum {m | m divides a} c) [part7] by MESON_TAC, hyp4;
          &0 <= Re (vsum {m | m divides b} c) [part8] by MESON_TAC, hyp4;
          Re (c 1) = &1 /\
          (forall m n. coprime (m,n) ==> Re (c (m * n)) = Re (c m) * Re (c n)) [first2]
          proof
            Re (c 1) = &1 /\
            (forall m n. coprime (m,n) ==> Re (c m * c n) = Re (c m) * Re (c n)) [sufficient6] by ASM_MESON_TAC [DIRICHLET_CHARACTER_EQ_1; RE_CX; REAL; CX_MUL], part, part2, part4, part5, part6, part7, part8;
          qed by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP DIRICHLET_CHARACTER_MUL th]), part, part2, part4, part5, part6, part7, part8, sufficient6;
          sum {d | d divides 1} (\m. Re (c m)) = &1 /\
          (forall m n.
               coprime (m,n)
               ==> sum {d | d divides m * n} (\m. Re (c m)) =
                   sum {d | d divides m} (\m. Re (c m)) *
                   sum {d | d divides n} (\m. Re (c m)))
          ==> &0 <= Re (vsum {m | m divides a * b} c) [second2]
          proof
            (coprime (a,b)
             ==> sum {d | d divides a * b} (\m. Re (c m)) =
                 sum {d | d divides a} (\m. Re (c m)) *
                 sum {d | d divides b} (\m. Re (c m)))
            ==> &0 <= Re (vsum {m | m divides a * b} c) [sufficient7] by ASM_SIMP_TAC
              [GSYM RE_VSUM;
              FINITE_DIVISORS;
              MULT_EQ_0;
              ARITH_RULE `1 < n ==> ~(n = 0)`;
              REAL_LE_MUL], part, part2, part4, part5, part6, part7, part8;
          qed by DISCH_THEN
            ((o) ((o) MP_TAC (SPECL [`a:num`; `b:num`]))
               CONJUNCT2), part, part2, part4, part5, part6, part7, part8, sufficient7;
          (Re (c 1) = &1 /\
           (forall m n. coprime (m,n) ==> Re (c (m * n)) = Re (c m) * Re (c n))
           ==> sum {d | d divides 1} (\m. Re (c m)) = &1 /\
               (forall m n.
                    coprime (m,n)
                    ==> sum {d | d divides m * n} (\m. Re (c m)) =
                        sum {d | d divides m} (\m. Re (c m)) *
                        sum {d | d divides n} (\m. Re (c m))))
          ==> &0 <= Re (vsum {m | m divides a * b} c) [sufficient5] by ANTS_TAC, part, part2, part4, part5, part6, part7, part8, first2, second2;
          (real_multiplicative (\m. Re (c m))
           ==> real_multiplicative (\n. sum {d | d divides n} (\m. Re (c m))))
          ==> &0 <= Re (vsum {m | m divides a * b} c) [sufficient4] by REWRITE_TAC [real_multiplicative], sufficient5;
        qed by MP_TAC (ISPEC `\m:num. Re(c m)` REAL_MULTIPLICATIVE_DIVISORSUM), part, part2, part4, part5, part6, part7, part8, sufficient4;
        thus forall p k.
            prime p /\ ~(k = 0) ==> &0 <= Re (vsum {m | m divides p EXP k} c) by ASM_MESON_TAC [DIRICHLET_CHARACTER_DIVISORSUM_PRIMEPOW_POS], part, part2;
      end;
      forall n. 1 < n ==> &0 <= Re (vsum {m | m divides n} c) [sufficient2] by MATCH_MP_TAC INDUCT_COPRIME_STRONG, sufficient3;
      1 < n ==> &0 <= Re (vsum {m | m divides n} c) [sufficient] by SPEC_TAC (`n:num`, `n:num`), part, part2, sufficient2;
    qed by MATCH_MP_TAC, sufficient, hyp3;
  end;
qed by FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE `~(n = 0) ==> n = 1 \/ 1 < n`))), part, part2, part3, first, second;
|miz}));;

let lemma = Miz3_inline.prove
 (`!x n. &0 <= x /\ x <= &1 ==> &1 - &n * x <= (&1 - x) pow n`,
  ("@binding:100/dirichlet.ml:1463:4:lemma:0", {miz|forall x n. &0 <= x /\ x <= &1 ==> &1 - &n * x <= (&1 - x) pow n
proof
  forall x.
      &0 <= x /\ x <= &1 ==> (forall n. &1 - &n * x <= (&1 - x) pow n) [sufficient]
  proof
    let x be real;
    assume &0 <= x /\ x <= &1 [hyp];
    &1 - &0 * x <= (&1 - x) pow 0 [base] by (REWRITE_TAC [real_pow] THEN REAL_ARITH_TAC), hyp;
    now [step]
      let n be num;
      assume &1 - &n * x <= (&1 - x) pow n [hyp2];
      thus &1 - &(SUC n) * x <= (&1 - x) pow SUC n
      proof
        exists y. &1 - &(SUC n) * x <= y /\ y <= (&1 - x) * (&1 - x) pow n [sufficient3]
        proof
          take (&1 - x) * (&1 - &n * x);
          &0 <= &n * x * x [sufficient5] by SIMP_TAC [REAL_LE_MUL; REAL_POS; REAL_LE_SQUARE];
          &1 - (&n + &1) * x <= (&1 - x) * (&1 - &n * x) [sufficient4] by MATCH_MP_TAC
            (REAL_ARITH
               `&0 <= n * x * x ==> &1 - (n + &1) * x <= (&1 - x) * (&1 - n * x)`), sufficient5;
        qed by ASM_SIMP_TAC [REAL_LE_LMUL; REAL_SUB_LE; GSYM REAL_OF_NUM_SUC], hyp, hyp2, sufficient4;
        &1 - &(SUC n) * x <= (&1 - x) * (&1 - x) pow n [sufficient2] by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
      qed by REWRITE_TAC [real_pow], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let LFUNCTION_NONZERO_REAL = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d) /\ (!n. real(c n))
         ==> ~(Lfunction c = Cx(&0))`,
  ("@binding:100/dirichlet.ml:1473:4:LFUNCTION_NONZERO_REAL:0", {miz|!d c.
    dirichlet_character d c /\ ~(c = chi_0 d) /\ (!n. real (c n))
    ==> ~(Lfunction c = Cx (real_of_num 0)) [1]
proof
  !d c.
      Lfunction c = Cx (real_of_num 0)
      ==> (!n. real (c n))
      ==> ~(c = chi_0 d)
      ==> dirichlet_character d c
      ==> F [2]
  proof
    let d be num;
    let c be num->real^2;
    assume Lfunction c = Cx (real_of_num 0) [3];
    assume !n. real (c n) [4];
    assume ~(c = chi_0 d) [5];
    assume dirichlet_character d c [6];
    ~(d = 1) ==> ~(d = 0) ==> F [7]
    proof
      assume ~(d = 1) [8];
      assume ~(d = 0) [9];
      !(z:real^2).
          (real_lt:real->real->bool)
          ((vector_norm:real^2->real) (z:real^2))
          ((real_of_num:num->real) 1)
          ==> (summable:(num->bool)->(num->real^2)->bool)
              ((from:num->num->bool) 1)
              (\(n:num).
                   (complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                   ((complex_div:real^2->real^2->real^2)
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (n:num))
                   ((vector_sub:real^2->real^2->real^2)
                    ((Cx:real->real^2) ((real_of_num:num->real) 1))
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))))) [10]
      proof
        let z be real^2;
        (real_lt:real->real->bool)
        ((vector_norm:real^2->real) (z:real^2))
        ((real_of_num:num->real) 1)
        ==> (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 1)
            (\(n:num).
                 (complex_mul:real^2->real^2->real^2)
                 ((c:num->real^2) (n:num))
                 ((complex_div:real^2->real^2->real^2)
                  ((complex_pow:real^2->num->real^2) (z:real^2)
                  (n:num))
                 ((vector_sub:real^2->real^2->real^2)
                  ((Cx:real->real^2) ((real_of_num:num->real) 1))
                 ((complex_pow:real^2->num->real^2) (z:real^2) (n:num))))) [11]
        proof
          assume real_lt (vector_norm z) (real_of_num 1) [12];
          (z:real^2) = (Cx:real->real^2) ((real_of_num:num->real) 0)
          ==> (summable:(num->bool)->(num->real^2)->bool)
              ((from:num->num->bool) 1)
              (\(n:num).
                   (complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                   ((complex_div:real^2->real^2->real^2)
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (n:num))
                   ((vector_sub:real^2->real^2->real^2)
                    ((Cx:real->real^2) ((real_of_num:num->real) 1))
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))))) [13]
          proof
            assume z = Cx (real_of_num 0) [14];
            !x.
                2 <= x
                ==> Cx (real_of_num 0) =
                    complex_mul (c x)
                    (complex_div (Cx (real_of_num 0))
                    (vector_sub (Cx (real_of_num 1))
                    (Cx (real_of_num 0)))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC COMPLEX_RING),6,5,4,3,9,8,12,14;
            !(x:num).
                (x:num) IN (from:num->num->bool) 2
                ==> (vec:num->real^2) 0 =
                    (complex_mul:real^2->real^2->real^2)
                    ((c:num->real^2) (x:num))
                    ((complex_div:real^2->real^2->real^2)
                     ((complex_pow:real^2->num->real^2) (z:real^2)
                     (x:num))
                    ((vector_sub:real^2->real^2->real^2)
                     ((Cx:real->real^2) ((real_of_num:num->real) 1))
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (x:num)))) [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_VEC_0;
  COMPLEX_POW_ZERO;
  IN_FROM;
  ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),6,5,4,3,9,8,12,14,15;
            (!(x:num).
                 (x:num) IN (from:num->num->bool) 2
                 ==> (\(n:num).
                          (Cx:real->real^2) ((real_of_num:num->real) 0))
                     (x:num) =
                     (\(n:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (n:num))
                          ((complex_div:real^2->real^2->real^2)
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (n:num))
                          ((vector_sub:real^2->real^2->real^2)
                           ((Cx:real->real^2)
                           ((real_of_num:num->real) 1))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num)))))
                     (x:num)) /\
            (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 2)
            (\(n:num). (Cx:real->real^2) ((real_of_num:num->real) 0)) [17]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_VEC_0; SUMMABLE_0])),6,5,4,3,9,8,12,14,16;
            ?(f:num->real^2).
                (!(x:num).
                     (x:num) IN (from:num->num->bool) 2
                     ==> (f:num->real^2) (x:num) =
                         (\(n:num).
                              (complex_mul:real^2->real^2->real^2)
                              ((c:num->real^2) (n:num))
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num)))))
                         (x:num)) /\
                (summable:(num->bool)->(num->real^2)->bool)
                ((from:num->num->bool) 2)
                (f:num->real^2) [18]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. Cx(&0)"))),6,5,4,3,9,8,12,14,17;
            (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 2)
            (\(n:num).
                 (complex_mul:real^2->real^2->real^2)
                 ((c:num->real^2) (n:num))
                 ((complex_div:real^2->real^2->real^2)
                  ((complex_pow:real^2->num->real^2) (z:real^2)
                  (n:num))
                 ((vector_sub:real^2->real^2->real^2)
                  ((Cx:real->real^2) ((real_of_num:num->real) 1))
                 ((complex_pow:real^2->num->real^2) (z:real^2) (n:num))))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_EQ),6,5,4,3,9,8,12,14,18;
            ?(m:num).
                (summable:(num->bool)->(num->real^2)->bool)
                ((from:num->num->bool) (m:num))
                (\(n:num).
                     (complex_mul:real^2->real^2->real^2)
                     ((c:num->real^2) (n:num))
                     ((complex_div:real^2->real^2->real^2)
                      ((complex_pow:real^2->num->real^2) (z:real^2)
                      (n:num))
                     ((vector_sub:real^2->real^2->real^2)
                      ((Cx:real->real^2) ((real_of_num:num->real) 1))
                     ((complex_pow:real^2->num->real^2) (z:real^2)
                     (n:num))))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2")),6,5,4,3,9,8,12,14,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_FROM_ELSEWHERE),6,5,4,3,9,8,12,14,20;
          ~((z:real^2) = (Cx:real->real^2) ((real_of_num:num->real) 0))
          ==> (summable:(num->bool)->(num->real^2)->bool)
              ((from:num->num->bool) 1)
              (\(n:num).
                   (complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                   ((complex_div:real^2->real^2->real^2)
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (n:num))
                   ((vector_sub:real^2->real^2->real^2)
                    ((Cx:real->real^2) ((real_of_num:num->real) 1))
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))))) [21]
          proof
            assume ~(z = Cx (real_of_num 0)) [22];
            !(N:num).
                (real_lt:real->real->bool)
                ((real_pow:real->num->real)
                 ((vector_norm:real^2->real) (z:real^2))
                (N:num))
                ((real_div:real->real->real)
                 ((real_of_num:num->real) 1)
                ((real_of_num:num->real) 2))
                ==> (!(n':num).
                         ((n':num) >= (N:num) /\
                          (n':num) IN (from:num->num->bool) 1) /\
                         (num_coprime:num#num->bool) ((d:num),(n':num))
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n':num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n':num)))))
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real) 2)
                             ((real_pow:real->num->real)
                              ((vector_norm:real^2->real) (z:real^2))
                             (n':num))))) [23]
            proof
              let N be num;
              (real_lt:real->real->bool)
              ((real_pow:real->num->real)
               ((vector_norm:real^2->real) (z:real^2))
              (N:num))
              ((real_div:real->real->real) ((real_of_num:num->real) 1)
              ((real_of_num:num->real) 2))
              ==> (!(n':num).
                       ((n':num) >= (N:num) /\
                        (n':num) IN (from:num->num->bool) 1) /\
                       (num_coprime:num#num->bool) ((d:num),(n':num))
                       ==> (real_le:real->real->bool)
                           ((vector_norm:real^2->real)
                           ((complex_div:real^2->real^2->real^2)
                            ((complex_pow:real^2->num->real^2)
                             (z:real^2)
                            (n':num))
                           ((vector_sub:real^2->real^2->real^2)
                            ((Cx:real->real^2)
                            ((real_of_num:num->real) 1))
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (n':num)))))
                           ((real_abs:real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real) 2)
                           ((real_pow:real->num->real)
                            ((vector_norm:real^2->real) (z:real^2))
                           (n':num))))) [24]
              proof
                assume real_lt (real_pow (vector_norm z) N)
                       (real_div (real_of_num 1) (real_of_num 2)) [25];
                !(n:num).
                    ((n:num) >= (N:num) /\
                     (n:num) IN (from:num->num->bool) 1) /\
                    (num_coprime:num#num->bool) ((d:num),(n:num))
                    ==> (real_le:real->real->bool)
                        ((vector_norm:real^2->real)
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num)))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [26]
                proof
                  let n be num;
                  (num_coprime:num#num->bool) ((d:num),(n:num))
                  ==> (n:num) IN (from:num->num->bool) 1
                  ==> (N:num) <= (n:num)
                  ==> (real_le:real->real->bool)
                      ((vector_norm:real^2->real)
                      ((complex_div:real^2->real^2->real^2)
                       ((complex_pow:real^2->num->real^2) (z:real^2)
                       (n:num))
                      ((vector_sub:real^2->real^2->real^2)
                       ((Cx:real->real^2) ((real_of_num:num->real) 1))
                      ((complex_pow:real^2->num->real^2) (z:real^2)
                      (n:num)))))
                      ((real_abs:real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real) 2)
                      ((real_pow:real->num->real)
                       ((vector_norm:real^2->real) (z:real^2))
                      (n:num)))) [27]
                  proof
                    assume num_coprime (d,n) [28];
                    assume (n:num) IN (from:num->num->bool) 1 [29];
                    assume N <= n [30];
                    real_le (real_of_num 0) (vector_norm z) /\
                    real_le (vector_norm z) (real_of_num 1) /\
                    N <= n [31]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_LE; NORM_POS_LE]),6,5,4,3,9,8,12,22,25,30,29,28;
                    real_le (real_pow (vector_norm z) n)
                    (real_pow (vector_norm z) N) [32]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO_INV),6,5,4,3,9,8,12,22,25,30,29,28,31;
                    real_le (vector_norm (complex_pow z n))
                    (real_pow (vector_norm z) N) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POW]),6,5,4,3,9,8,12,22,25,30,29,28,32;
                    real_le (vector_norm (complex_pow z n))
                    (real_pow (vector_norm z) N) /\
                    real_le (real_pow (vector_norm z) N)
                    (real_div (real_of_num 1) (real_of_num 2)) [34]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE]),6,5,4,3,9,8,12,22,25,30,29,28,33;
                    ?y.
                        real_le (vector_norm (complex_pow z n)) y /\
                        real_le y
                        (real_div (real_of_num 1) (real_of_num 2)) [35]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "norm(z:complex) pow N")),6,5,4,3,9,8,12,22,25,30,29,28,34;
                    real_le (vector_norm (complex_pow z n))
                    (real_div (real_of_num 1) (real_of_num 2)) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,9,8,12,22,25,30,29,28,35;
                    real_le (vector_norm (complex_pow z n))
                    (real_sub (real_abs (real_of_num 1))
                    (real_div (real_of_num 1) (real_of_num 2))) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),6,5,4,3,9,8,12,22,25,30,29,28,36;
                    real_le (vector_norm (complex_pow z n))
                    (real_sub (vector_norm (Cx (real_of_num 1)))
                    (real_div (real_of_num 1) (real_of_num 2))) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX]),6,5,4,3,9,8,12,22,25,30,29,28,37;
                    real_le (real_div (real_of_num 1) (real_of_num 2))
                    (vector_norm
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH (parse_term "norm(z) <= norm(w) - h ==> h <= norm(w - z)"))),6,5,4,3,9,8,12,22,25,30,29,28,38;
                    real_lt (real_of_num 0)
                    (real_div (real_of_num 1) (real_of_num 2)) /\
                    real_le (real_div (real_of_num 1) (real_of_num 2))
                    (vector_norm
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),6,5,4,3,9,8,12,22,25,30,29,28,39;
                    real_le
                    (real_inv
                    (vector_norm
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_inv
                    (real_div (real_of_num 1) (real_of_num 2))) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),6,5,4,3,9,8,12,22,25,30,29,28,40;
                    real_le
                    (real_inv
                    (vector_norm
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_of_num 2) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (REAL_ARITH (parse_term "&2 = inv(&1 / &2)"))),6,5,4,3,9,8,12,22,25,30,29,28,41;
                    real_le
                    (vector_norm
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_of_num 2) [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_INV]),6,5,4,3,9,8,12,22,25,30,29,28,42;
                    real_le (real_of_num 0)
                    (real_pow (vector_norm z) n) /\
                    real_le
                    (vector_norm
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_of_num 2) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_POW_LE; NORM_POS_LE]),6,5,4,3,9,8,12,22,25,30,29,28,43;
                    real_le
                    (real_mul (real_pow (vector_norm z) n)
                    (vector_norm
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n)))))
                    (real_mul (real_pow (vector_norm z) n)
                    (real_of_num 2)) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,3,9,8,12,22,25,30,29,28,44;
                    real_le
                    (vector_norm
                    (complex_div (complex_pow z n)
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_mul (real_pow (vector_norm z) n)
                    (real_of_num 2)) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_POW]),6,5,4,3,9,8,12,22,25,30,29,28,45;
                    real_le
                    (vector_norm
                    (complex_div (complex_pow z n)
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))
                    (real_mul (real_of_num 2)
                    (real_pow (vector_norm z) n)) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),6,5,4,3,9,8,12,22,25,30,29,28,46;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NORM; REAL_ABS_NUM; REAL_ABS_POW]),6,5,4,3,9,8,12,22,25,30,29,28,47;
                  ((N:num) <= (n:num) /\
                   (n:num) IN (from:num->num->bool) 1) /\
                  (num_coprime:num#num->bool) ((d:num),(n:num))
                  ==> (real_le:real->real->bool)
                      ((vector_norm:real^2->real)
                      ((complex_div:real^2->real^2->real^2)
                       ((complex_pow:real^2->num->real^2) (z:real^2)
                       (n:num))
                      ((vector_sub:real^2->real^2->real^2)
                       ((Cx:real->real^2) ((real_of_num:num->real) 1))
                      ((complex_pow:real^2->num->real^2) (z:real^2)
                      (n:num)))))
                      ((real_abs:real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real) 2)
                      ((real_pow:real->num->real)
                       ((vector_norm:real^2->real) (z:real^2))
                      (n:num)))) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,8,12,22,25,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GE]),6,5,4,3,9,8,12,22,25,48;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),6,5,4,3,9,8,12,22,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,8,12,22,24;
            !(n:num).
                (real_lt:real->real->bool)
                ((real_pow:real->num->real)
                 ((vector_norm:real^2->real) (z:real^2))
                (n:num))
                ((real_div:real->real->real)
                 ((real_of_num:num->real) 1)
                ((real_of_num:num->real) 2))
                ==> (!(n':num).
                         ((n':num) >= (n:num) /\
                          (n':num) IN (from:num->num->bool) 1) /\
                         (num_coprime:num#num->bool) ((d:num),(n':num))
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n':num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n':num)))))
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real) 2)
                             ((real_pow:real->num->real)
                              ((vector_norm:real^2->real) (z:real^2))
                             (n':num))))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "N:num")),6,5,4,3,9,8,12,22,23;
            (?(n:num).
                 (real_lt:real->real->bool)
                 ((real_pow:real->num->real)
                  ((vector_norm:real^2->real) (z:real^2))
                 (n:num))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real) 1)
                 ((real_of_num:num->real) 2)))
            ==> (?(N:num).
                     !(n:num).
                         ((n:num) >= (N:num) /\
                          (n:num) IN (from:num->num->bool) 1) /\
                         (num_coprime:num#num->bool) ((d:num),(n:num))
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n:num)))))
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real) 2)
                             ((real_pow:real->num->real)
                              ((vector_norm:real^2->real) (z:real^2))
                             (n:num))))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,9,8,12,22,49;
            ((real_lt:real->real->bool)
             ((vector_norm:real^2->real) (z:real^2))
             ((real_of_num:num->real) 1)
             ==> (?(n:num).
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real)
                       ((vector_norm:real^2->real) (z:real^2))
                      (n:num))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real) 1)
                      ((real_of_num:num->real) 2))))
            ==> (?(N:num).
                     !(n:num).
                         ((n:num) >= (N:num) /\
                          (n:num) IN (from:num->num->bool) 1) /\
                         (num_coprime:num#num->bool) ((d:num),(n:num))
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n:num)))))
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real) 2)
                             ((real_pow:real->num->real)
                              ((vector_norm:real^2->real) (z:real^2))
                             (n:num))))) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,12,22,50;
            ((real_lt:real->real->bool) ((real_of_num:num->real) 0)
             ((real_div:real->real->real) ((real_of_num:num->real) 1)
             ((real_of_num:num->real) 2)) /\
             (real_lt:real->real->bool)
             ((vector_norm:real^2->real) (z:real^2))
             ((real_of_num:num->real) 1)
             ==> (?(n:num).
                      (real_lt:real->real->bool)
                      ((real_pow:real->num->real)
                       ((vector_norm:real^2->real) (z:real^2))
                      (n:num))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real) 1)
                      ((real_of_num:num->real) 2))))
            ==> (?(N:num).
                     !(n:num).
                         ((n:num) >= (N:num) /\
                          (n:num) IN (from:num->num->bool) 1) /\
                         (num_coprime:num#num->bool) ((d:num),(n:num))
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n:num)))))
                             ((real_abs:real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real) 2)
                             ((real_pow:real->num->real)
                              ((vector_norm:real^2->real) (z:real^2))
                             (n:num))))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),6,5,4,3,9,8,12,22,51;
            ?(N:num).
                !(n:num).
                    ((n:num) >= (N:num) /\
                     (n:num) IN (from:num->num->bool) 1) /\
                    (num_coprime:num#num->bool) ((d:num),(n:num))
                    ==> (real_le:real->real->bool)
                        ((vector_norm:real^2->real)
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num)))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "norm(z:complex)"; parse_term "&1 / &2"]
     REAL_ARCH_POW_INV)),6,5,4,3,9,8,12,22,52;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (if (num_coprime:num#num->bool)
                            ((d:num),(n:num))
                         then (real_le:real->real->bool)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num)))))
                              ((real_abs:real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 2)
                              ((real_pow:real->num->real)
                               ((vector_norm:real^2->real) (z:real^2))
                              (n:num))))
                         else (T:bool)) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(p ==> (if q then x else T)) <=> p /\\ q ==> x")]),6,5,4,3,9,8,12,22,53;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (if (num_coprime:num#num->bool)
                            ((d:num),(n:num))
                         then (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 1)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))))))
                              ((real_abs:real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 2)
                              ((real_pow:real->num->real)
                               ((vector_norm:real^2->real) (z:real^2))
                              (n:num))))
                         else (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 0)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))))))
                              ((real_abs:real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 2)
                              ((real_pow:real->num->real)
                               ((vector_norm:real^2->real) (z:real^2))
                              (n:num))))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_LZERO; REAL_MUL_LID; REAL_ABS_POS; REAL_LE_MUL]),6,5,4,3,9,8,12,22,54;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (if (num_coprime:num#num->bool)
                            ((d:num),(n:num))
                         then (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 1)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))))))
                         else (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real) 0)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num)))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),6,5,4,3,9,8,12,22,55;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (real_le:real->real->bool)
                        (if (num_coprime:num#num->bool)
                            ((d:num),(n:num))
                         then (real_mul:real->real->real)
                              ((real_of_num:num->real) 1)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num)))))
                         else (real_mul:real->real->real)
                              ((real_of_num:num->real) 0)
                              ((vector_norm:real^2->real)
                              ((complex_div:real^2->real^2->real^2)
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num))
                              ((vector_sub:real^2->real^2->real^2)
                               ((Cx:real->real^2)
                               ((real_of_num:num->real) 1))
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),6,5,4,3,9,8,12,22,56;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (real_le:real->real->bool)
                        ((if (num_coprime:num#num->bool)
                             ((d:num),(n:num))
                          then (real_mul:real->real->real)
                               ((real_of_num:num->real) 1)
                          else (real_mul:real->real->real)
                               ((real_of_num:num->real) 0))
                        ((vector_norm:real^2->real)
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),6,5,4,3,9,8,12,22,57;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         (if (num_coprime:num#num->bool)
                             ((d:num),(n:num))
                          then ((real_of_num:num->real) 1)
                          else ((real_of_num:num->real) 0))
                        ((vector_norm:real^2->real)
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),6,5,4,3,9,8,12,22,58;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((vector_norm:real^2->real)
                         ((c:num->real^2) (n:num)))
                        ((vector_norm:real^2->real)
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM th])),6,5,4,3,9,8,12,22,59;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num) /\
                    (n:num) IN (from:num->num->bool) 1
                    ==> (real_le:real->real->bool)
                        ((vector_norm:real^2->real)
                        ((complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (n:num))
                        ((complex_div:real^2->real^2->real^2)
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))
                        ((vector_sub:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                        ((complex_pow:real^2->num->real^2) (z:real^2)
                        (n:num))))))
                        ((real_abs:real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real) 2)
                        ((real_pow:real->num->real)
                         ((vector_norm:real^2->real) (z:real^2))
                        (n:num)))) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_MUL]),6,5,4,3,9,8,12,22,60;
            (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 1)
            (\(n:num).
                 (Cx:real->real^2)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real) 2)
                 ((real_pow:real->num->real)
                  ((vector_norm:real^2->real) (z:real^2))
                 (n:num)))) /\
            (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num) /\
                     (n:num) IN (from:num->num->bool) 1
                     ==> (real_le:real->real->bool)
                         ((vector_norm:real^2->real)
                         ((complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (n:num))
                         ((complex_div:real^2->real^2->real^2)
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))
                         ((vector_sub:real^2->real^2->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real) 1))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))))))
                         ((vector_norm:real^2->real)
                         ((Cx:real->real^2)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real) 2)
                         ((real_pow:real->num->real)
                          ((vector_norm:real^2->real) (z:real^2))
                         (n:num)))))) [62] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CX_MUL;
  CX_POW;
  SUMMABLE_COMPLEX_LMUL;
  COMPLEX_NORM_CX;
  REAL_ABS_NORM;
  SUMMABLE_GP]),6,5,4,3,9,8,12,22,61;
            (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 1)
            (\(n:num).
                 (Cx:real->real^2)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real) 2)
                 ((real_pow:real->num->real)
                  ((vector_norm:real^2->real) (z:real^2))
                 (n:num)))) /\
            (!(n:num).
                 (n:num) IN (from:num->num->bool) 1
                 ==> (real_le:real->real->bool)
                     ((real_of_num:num->real) 0)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real) 2)
                     ((real_pow:real->num->real)
                      ((vector_norm:real^2->real) (z:real^2))
                     (n:num)))) /\
            (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num) /\
                     (n:num) IN (from:num->num->bool) 1
                     ==> (real_le:real->real->bool)
                         ((vector_norm:real^2->real)
                         ((complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (n:num))
                         ((complex_div:real^2->real^2->real^2)
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))
                         ((vector_sub:real^2->real^2->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real) 1))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))))))
                         ((vector_norm:real^2->real)
                         ((Cx:real->real^2)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real) 2)
                         ((real_pow:real->num->real)
                          ((vector_norm:real^2->real) (z:real^2))
                         (n:num)))))) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_MUL; REAL_POS; REAL_POW_LE; NORM_POS_LE]),6,5,4,3,9,8,12,22,62;
            (summable:(num->bool)->(num->real^2)->bool)
            ((from:num->num->bool) 1)
            (\(n:num).
                 (Cx:real->real^2)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real) 2)
                 ((real_pow:real->num->real)
                  ((vector_norm:real^2->real) (z:real^2))
                 (n:num)))) /\
            (!(n:num).
                 (n:num) IN (from:num->num->bool) 1
                 ==> (real:real^2->bool)
                     ((\(n:num).
                           (Cx:real->real^2)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real) 2)
                           ((real_pow:real->num->real)
                            ((vector_norm:real^2->real) (z:real^2))
                           (n:num))))
                     (n:num)) /\
                     (real_le:real->real->bool)
                     ((real_of_num:num->real) 0)
                     ((Re:real^2->real)
                     ((\(n:num).
                           (Cx:real->real^2)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real) 2)
                           ((real_pow:real->num->real)
                            ((vector_norm:real^2->real) (z:real^2))
                           (n:num))))
                     (n:num)))) /\
            (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num) /\
                     (n:num) IN (from:num->num->bool) 1
                     ==> (real_le:real->real->bool)
                         ((vector_norm:real^2->real)
                         ((\(n:num).
                               (complex_mul:real^2->real^2->real^2)
                               ((c:num->real^2) (n:num))
                               ((complex_div:real^2->real^2->real^2)
                                ((complex_pow:real^2->num->real^2)
                                 (z:real^2)
                                (n:num))
                               ((vector_sub:real^2->real^2->real^2)
                                ((Cx:real->real^2)
                                ((real_of_num:num->real) 1))
                               ((complex_pow:real^2->num->real^2)
                                (z:real^2)
                               (n:num)))))
                         (n:num)))
                         ((vector_norm:real^2->real)
                         ((\(n:num).
                               (Cx:real->real^2)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real) 2)
                               ((real_pow:real->num->real)
                                ((vector_norm:real^2->real) (z:real^2))
                               (n:num))))
                         (n:num)))) [64]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_CX; RE_CX])),6,5,4,3,9,8,12,22,63;
            ?(g:num->real^2).
                (summable:(num->bool)->(num->real^2)->bool)
                ((from:num->num->bool) 1)
                (g:num->real^2) /\
                (!(n:num).
                     (n:num) IN (from:num->num->bool) 1
                     ==> (real:real^2->bool) ((g:num->real^2) (n:num)) /\
                         (real_le:real->real->bool)
                         ((real_of_num:num->real) 0)
                         ((Re:real^2->real) ((g:num->real^2) (n:num)))) /\
                (?(N:num).
                     !(n:num).
                         (n:num) >= (N:num) /\
                         (n:num) IN (from:num->num->bool) 1
                         ==> (real_le:real->real->bool)
                             ((vector_norm:real^2->real)
                             ((\(n:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((c:num->real^2) (n:num))
                                   ((complex_div:real^2->real^2->real^2)
                                    ((complex_pow:real^2->num->real^2)
                                     (z:real^2)
                                    (n:num))
                                   ((vector_sub:real^2->real^2->real^2)
                                    ((Cx:real->real^2)
                                    ((real_of_num:num->real) 1))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (n:num)))))
                             (n:num)))
                             ((vector_norm:real^2->real)
                             ((g:num->real^2) (n:num)))) [65]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. Cx(&2 * norm(z:complex) pow n)"))),6,5,4,3,9,8,12,22,64;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SERIES_COMPARISON_COMPLEX),6,5,4,3,9,8,12,22,65;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z = Cx(&0)")),6,5,4,3,9,8,12,13,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,8,11;
      !(f:real^2->real^2).
          (!(z:real^2).
               (real_lt:real->real->bool)
               ((vector_norm:real^2->real) (z:real^2))
               ((real_of_num:num->real) 1)
               ==> ((\(n:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (n:num))
                         ((complex_div:real^2->real^2->real^2)
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))
                         ((vector_sub:real^2->real^2->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real) 1))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))))) sums
                    (f:real^2->real^2) (z:real^2))
                   ((from:num->num->bool) 1))
          ==> (F:bool) [66]
      proof
        let f be real^2->real^2;
        assume !(z:real^2).
                   (real_lt:real->real->bool)
                   ((vector_norm:real^2->real) (z:real^2))
                   ((real_of_num:num->real) 1)
                   ==> ((\(n:num).
                             (complex_mul:real^2->real^2->real^2)
                             ((c:num->real^2) (n:num))
                             ((complex_div:real^2->real^2->real^2)
                              ((complex_pow:real^2->num->real^2)
                               (z:real^2)
                              (n:num))
                             ((vector_sub:real^2->real^2->real^2)
                              ((Cx:real->real^2)
                              ((real_of_num:num->real) 1))
                             ((complex_pow:real^2->num->real^2)
                              (z:real^2)
                             (n:num))))) sums
                        (f:real^2->real^2) (z:real^2))
                       ((from:num->num->bool) 1) [67];
        !b.
            (\z n.
                 vector_sub
                 (complex_inv
                 (complex_mul (Cx (real_of_num n))
                 (vector_sub (Cx (real_of_num 1)) z)))
                 (complex_div (complex_pow z n)
                 (vector_sub (Cx (real_of_num 1)) (complex_pow z n)))) =
            b
            ==> F [68]
        proof
          let b be real^2->num->real^2;
          assume (\z n.
                      vector_sub
                      (complex_inv
                      (complex_mul (Cx (real_of_num n))
                      (vector_sub (Cx (real_of_num 1)) z)))
                      (complex_div (complex_pow z n)
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n)))) =
                 b [69];
          !(z:real^2).
              (real_lt:real->real->bool)
              ((vector_norm:real^2->real) (z:real^2))
              ((real_of_num:num->real) 1)
              ==> ((\(n:num).
                        (complex_mul:real^2->real^2->real^2)
                        ((c:num->real^2) (n:num))
                        ((b:real^2->num->real^2) (z:real^2) (n:num))) sums
                   (vector_neg:real^2->real^2)
                   ((f:real^2->real^2) (z:real^2)))
                  ((from:num->num->bool) 1) [70]
          proof
            let z be real^2;
            assume real_lt (vector_norm z) (real_of_num 1) [71];
            ((dirichlet_character:num->(num->real^2)->bool) (d:num)
             (c:num->real^2) /\
             ~((c:num->real^2) = (chi_0:num->num->real^2) (d:num))
             ==> ((\(n:num).
                       (complex_div:real^2->real^2->real^2)
                       ((c:num->real^2) (n:num))
                       ((Cx:real->real^2)
                       ((real_of_num:num->real) (n:num)))) sums
                  (Lfunction:(num->real^2)->real^2) (c:num->real^2))
                 ((from:num->num->bool) 1))
            ==> ((\(n:num).
                      (complex_mul:real^2->real^2->real^2)
                      ((c:num->real^2) (n:num))
                      ((complex_inv:real^2->real^2)
                      ((Cx:real->real^2)
                      ((real_of_num:num->real) (n:num))))) sums
                 (Cx:real->real^2) ((real_of_num:num->real) 0))
                ((from:num->num->bool) 1) [72]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; ""] (ASM_REWRITE_TAC [complex_div]),6,5,4,3,9,8,67,69,71;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((Cx:real->real^2) ((real_of_num:num->real) (n:num))))) sums
             (Cx:real->real^2) ((real_of_num:num->real) 0))
            ((from:num->num->bool) 1) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (MP_TAC (SPECL [parse_term "d:num"; parse_term "c:num->complex"] LFUNCTION)),6,5,4,3,9,8,67,69,71,72;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((Cx:real->real^2) ((real_of_num:num->real) (n:num)))))
                  ((complex_inv:real^2->real^2)
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  (z:real^2)))) sums
             (complex_mul:real^2->real^2->real^2)
             ((Cx:real->real^2) ((real_of_num:num->real) 0))
             ((complex_inv:real^2->real^2)
             ((vector_sub:real^2->real^2->real^2)
              ((Cx:real->real^2) ((real_of_num:num->real) 1))
             (z:real^2))))
            ((from:num->num->bool) 1) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (MATCH_MP_TAC SERIES_COMPLEX_RMUL),6,5,4,3,9,8,67,69,71,73;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((Cx:real->real^2) ((real_of_num:num->real) (n:num)))))
                  ((complex_inv:real^2->real^2)
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  (z:real^2)))) sums
             (Cx:real->real^2) ((real_of_num:num->real) 0))
            ((from:num->num->bool) 1) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (SUBST1_TAC (COMPLEX_RING (parse_term "Cx(&0) = Cx(&0) * inv(Cx(&1) - z)"))),6,5,4,3,9,8,67,69,71,74;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((complex_mul:real^2->real^2->real^2)
                   ((Cx:real->real^2)
                   ((real_of_num:num->real) (n:num)))
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  (z:real^2))))) sums
             (Cx:real->real^2) ((real_of_num:num->real) 0))
            ((from:num->num->bool) 1) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (REWRITE_TAC [COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC]),6,5,4,3,9,8,67,69,71,75;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((vector_sub:real^2->real^2->real^2)
                   ((complex_mul:real^2->real^2->real^2)
                    ((Cx:real->real^2)
                    ((real_of_num:num->real) (n:num)))
                   ((Cx:real->real^2) ((real_of_num:num->real) 1)))
                  ((complex_mul:real^2->real^2->real^2)
                   ((Cx:real->real^2)
                   ((real_of_num:num->real) (n:num)))
                  (z:real^2))))) sums
             (Cx:real->real^2) ((real_of_num:num->real) 0))
            ((from:num->num->bool) 1) /\
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((c:num->real^2) (n:num))
                  ((complex_div:real^2->real^2->real^2)
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  ((complex_pow:real^2->num->real^2) (z:real^2)
                  (n:num))))) sums
             (f:real^2->real^2) (z:real^2))
            ((from:num->num->bool) 1) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (ASM_SIMP_TAC [GSYM COMPLEX_SUB_LDISTRIB]),6,5,4,3,9,8,67,69,71,76;
            ((\(n:num).
                  (vector_sub:real^2->real^2->real^2)
                  ((complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                  ((complex_inv:real^2->real^2)
                  ((vector_sub:real^2->real^2->real^2)
                   ((complex_mul:real^2->real^2->real^2)
                    ((Cx:real->real^2)
                    ((real_of_num:num->real) (n:num)))
                   ((Cx:real->real^2) ((real_of_num:num->real) 1)))
                  ((complex_mul:real^2->real^2->real^2)
                   ((Cx:real->real^2)
                   ((real_of_num:num->real) (n:num)))
                  (z:real^2)))))
                  ((complex_mul:real^2->real^2->real^2)
                   ((c:num->real^2) (n:num))
                  ((complex_div:real^2->real^2->real^2)
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  ((complex_pow:real^2->num->real^2) (z:real^2)
                  (n:num)))))) sums
             (vector_sub:real^2->real^2->real^2)
             ((Cx:real->real^2) ((real_of_num:num->real) 0))
             ((f:real^2->real^2) (z:real^2)))
            ((from:num->num->bool) 1) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (MATCH_MP_TAC SERIES_SUB),6,5,4,3,9,8,67,69,71,77;
            ((\(n:num).
                  (complex_mul:real^2->real^2->real^2)
                  ((c:num->real^2) (n:num))
                  ((vector_sub:real^2->real^2->real^2)
                   ((complex_inv:real^2->real^2)
                   ((complex_mul:real^2->real^2->real^2)
                    ((Cx:real->real^2)
                    ((real_of_num:num->real) (n:num)))
                   ((vector_sub:real^2->real^2->real^2)
                    ((Cx:real->real^2) ((real_of_num:num->real) 1))
                   (z:real^2))))
                  ((complex_div:real^2->real^2->real^2)
                   ((complex_pow:real^2->num->real^2) (z:real^2)
                   (n:num))
                  ((vector_sub:real^2->real^2->real^2)
                   ((Cx:real->real^2) ((real_of_num:num->real) 1))
                  ((complex_pow:real^2->num->real^2) (z:real^2)
                  (n:num)))))) sums
             (vector_neg:real^2->real^2)
             ((f:real^2->real^2) (z:real^2)))
            ((from:num->num->bool) 1) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (REWRITE_TAC [COMPLEX_SUB_LDISTRIB; GSYM COMPLEX_SUB_LZERO]),6,5,4,3,9,8,67,69,71,78;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; ""] 1 (EXPAND_TAC "b"),6,5,4,3,9,8,67,69,71,79;
          (!(z:real^2).
               (real_lt:real->real->bool)
               ((vector_norm:real^2->real) (z:real^2))
               ((real_of_num:num->real) 1)
               ==> ((\(n:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (n:num))
                         ((b:real^2->num->real^2) (z:real^2) (n:num))) sums
                    (vector_neg:real^2->real^2)
                    ((f:real^2->real^2) (z:real^2)))
                   ((from:num->num->bool) 1))
          ==> (F:bool) [80]
          proof
            assume !(z:real^2).
                       (real_lt:real->real->bool)
                       ((vector_norm:real^2->real) (z:real^2))
                       ((real_of_num:num->real) 1)
                       ==> ((\(n:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((c:num->real^2) (n:num))
                                 ((b:real^2->num->real^2) (z:real^2)
                                 (n:num))) sums
                            (vector_neg:real^2->real^2)
                            ((f:real^2->real^2) (z:real^2)))
                           ((from:num->num->bool) 1) [81];
            !(z:real^2).
                (real_lt:real->real->bool)
                ((vector_norm:real^2->real) (z:real^2))
                ((real_of_num:num->real) 1)
                ==> ((\(n:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((vsum:(num->bool)->(num->real^2)->real^2)
                           {(d:num) | (num_divides:num->num->bool)
                                      (d:num)
                                      (n:num)}
                          (\(d:num). (c:num->real^2) (d:num)))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))) sums
                     (f:real^2->real^2) (z:real^2))
                    ((from:num->num->bool) 1) [82]
            proof
              let z be real^2;
              assume real_lt (vector_norm z) (real_of_num 1) [83];
              !k. 1 <= k ==> ~(complex_pow z k = Cx (real_of_num 1)) [84]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""] (ASM_MESON_TAC [COMPLEX_POW_EQ_1; LE_1; REAL_LT_REFL]),6,5,4,3,9,8,69,81,83;
              !x.
                  (\x.
                       (\x.
                            vsum (1..x)
                            (\n.
                                 complex_mul (complex_pow z x)
                                 (complex_mul (c n)
                                 (complex_div
                                  (complex_pow z (n - x MOD n))
                                 (vector_sub (Cx (real_of_num 1))
                                 (complex_pow z n))))))
                       x =
                       (\x.
                            vsum (1..x)
                            (\x'.
                                 complex_mul (c x')
                                 (complex_mul
                                  (complex_pow z (x' * SUC (x DIV x')))
                                 (complex_inv
                                 (vector_sub (Cx (real_of_num 1))
                                 (complex_pow z x'))))))
                       x)
                  x [85]
              proof
                let x be num;
                !n.
                    1 <= n /\ n <= x
                    ==> (\n.
                             complex_mul (complex_pow z x)
                             (complex_mul (c n)
                             (complex_div (complex_pow z (n - x MOD n))
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z n)))))
                        n =
                        (\x'.
                             complex_mul (c x')
                             (complex_mul
                              (complex_pow z (x' * SUC (x DIV x')))
                             (complex_inv
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z x')))))
                        n [86]
                proof
                  let n be num;
                  n <= x
                  ==> 1 <= n
                  ==> (\n.
                           complex_mul (complex_pow z x)
                           (complex_mul (c n)
                           (complex_div (complex_pow z (n - x MOD n))
                           (vector_sub (Cx (real_of_num 1))
                           (complex_pow z n)))))
                      n =
                      (\x'.
                           complex_mul (c x')
                           (complex_mul
                            (complex_pow z (x' * SUC (x DIV x')))
                           (complex_inv
                           (vector_sub (Cx (real_of_num 1))
                           (complex_pow z x')))))
                      n [87]
                  proof
                    assume n <= x [88];
                    assume 1 <= n [89];
                    x = x DIV n * n + x MOD n /\ x MOD n < n
                    ==> x + n - x MOD n = n + n * x DIV n [90]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] (ARITH_TAC),6,5,4,3,9,8,69,81,83,89,88;
                    (~(n = 0)
                     ==> x = x DIV n * n + x MOD n /\ x MOD n < n)
                    ==> x + n - x MOD n = n + n * x DIV n [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_1]),6,5,4,3,9,8,69,81,83,89,88,90;
                    x + n - x MOD n = n + n * x DIV n [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "x:num"; parse_term "n:num"] DIVISION)),6,5,4,3,9,8,69,81,83,89,88,91;
                    x + n - x MOD n = n * SUC (x DIV n) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES]),6,5,4,3,9,8,69,81,83,89,88,92;
                    complex_pow z (x + n - x MOD n) =
                    complex_pow z (n * SUC (x DIV n)) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,9,8,69,81,83,89,88,93;
                    complex_mul (complex_pow z x)
                    (complex_pow z (n - x MOD n)) =
                    complex_pow z (n * SUC (x DIV n)) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_POW_ADD]),6,5,4,3,9,8,69,81,83,89,88,94;
                    complex_mul (c n)
                    (complex_mul (complex_pow z x)
                    (complex_pow z (n - x MOD n))) =
                    complex_mul (c n)
                    (complex_pow z (n * SUC (x DIV n))) [96]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,9,8,69,81,83,89,88,95;
                    complex_mul (complex_mul (complex_pow z x) (c n))
                    (complex_pow z (n - x MOD n)) =
                    complex_mul (c n)
                    (complex_pow z (n * SUC (x DIV n))) [97]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COMPLEX_RING (parse_term "(zx * cn) * zn = cn * zx * zn")]),6,5,4,3,9,8,69,81,83,89,88,96;
                    complex_mul
                    (complex_mul (complex_mul (complex_pow z x) (c n))
                    (complex_pow z (n - x MOD n))) =
                    complex_mul
                    (complex_mul (c n)
                    (complex_pow z (n * SUC (x DIV n)))) [98]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,9,8,69,81,83,89,88,97;
                    complex_mul
                    (complex_mul (complex_mul (complex_pow z x) (c n))
                    (complex_pow z (n - x MOD n)))
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))) =
                    complex_mul
                    (complex_mul (c n)
                    (complex_pow z (n * SUC (x DIV n))))
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))) [99]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (AP_THM_TAC),6,5,4,3,9,8,69,81,83,89,88,98;
                    complex_mul (complex_pow z x)
                    (complex_mul (c n)
                    (complex_div (complex_pow z (n - x MOD n))
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n)))) =
                    complex_mul (c n)
                    (complex_mul (complex_pow z (n * SUC (x DIV n)))
                    (complex_inv
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n)))) [100]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (REWRITE_TAC [complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC]),6,5,4,3,9,8,69,81,83,89,88,99;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,3,9,8,69,81,83,89,88,100;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (STRIP_TAC)),6,5,4,3,9,8,69,81,83,87;
                !x'.
                    1 <= x' /\ x' <= x
                    ==> (\n.
                             complex_mul (complex_pow z x)
                             (complex_mul (c n)
                             (complex_div (complex_pow z (n - x MOD n))
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z n)))))
                        x' =
                        (\x'.
                             complex_mul (c x')
                             (complex_mul
                              (complex_pow z (x' * SUC (x DIV x')))
                             (complex_inv
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z x')))))
                        x' [101]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (X_GEN_TAC (parse_term "n:num"))),6,5,4,3,9,8,69,81,83,86;
                vsum (1..x)
                (\n.
                     complex_mul (complex_pow z x)
                     (complex_mul (c n)
                     (complex_div (complex_pow z (n - x MOD n))
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z n))))) =
                vsum (1..x)
                (\x'.
                     complex_mul (c x')
                     (complex_mul (complex_pow z (x' * SUC (x DIV x')))
                     (complex_inv
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z x'))))) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC VSUM_EQ_NUMSEG),6,5,4,3,9,8,69,81,83,101;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [])),6,5,4,3,9,8,69,81,83,102;
              eventually
              (\x.
                   (\x.
                        vsum (1..x)
                        (\n.
                             complex_mul (complex_pow z x)
                             (complex_mul (c n)
                             (complex_div (complex_pow z (n - x MOD n))
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z n))))))
                   x =
                   (\x.
                        vsum (1..x)
                        (\x'.
                             complex_mul (c x')
                             (complex_mul
                              (complex_pow z (x' * SUC (x DIV x')))
                             (complex_inv
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z x'))))))
                   x)
              sequentially [103]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY)),6,5,4,3,9,8,69,81,83,85;
              !x.
                  (\x.
                       real_le
                       (vector_norm
                       ((\x.
                             vsum (1..x)
                             (\n.
                                  complex_mul (complex_pow z x)
                                  (complex_mul (c n)
                                  (complex_div
                                   (complex_pow z (n - x MOD n))
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow z n))))))
                       x))
                       (vector_norm
                       ((\x.
                             complex_mul
                             (Cx
                             (real_div (vector_norm z)
                             (real_sub (real_of_num 1) (vector_norm z))))
                             (complex_mul (Cx (real_of_num x))
                             (complex_pow z x)))
                       x)))
                  x [104]
              proof
                let x be num;
                !n.
                    n IN 1..x
                    ==> real_le
                        (real_mul (vector_norm (complex_pow z x))
                        (real_mul (vector_norm (c n))
                        (vector_norm
                        (complex_div (complex_pow z (n - x MOD n))
                        (vector_sub (Cx (real_of_num 1))
                        (complex_pow z n))))))
                        (real_mul
                         (real_div (real_abs (vector_norm z))
                         (real_abs
                         (real_sub (real_of_num 1) (vector_norm z))))
                        (vector_norm (complex_pow z x))) [105]
                proof
                  let n be num;
                  n <= x
                  ==> 1 <= n
                  ==> real_le
                      (real_mul (vector_norm (complex_pow z x))
                      (real_mul (vector_norm (c n))
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))))
                      (real_mul
                       (real_div (real_abs (vector_norm z))
                       (real_abs
                       (real_sub (real_of_num 1) (vector_norm z))))
                      (vector_norm (complex_pow z x))) [106]
                  proof
                    assume n <= x [107];
                    assume 1 <= n [108];
                    num_coprime (d,n)
                    ==> real_le
                        (real_mul (vector_norm (complex_pow z x))
                        (real_mul (real_of_num 1)
                        (vector_norm
                        (complex_div (complex_pow z (n - x MOD n))
                        (vector_sub (Cx (real_of_num 1))
                        (complex_pow z n))))))
                        (real_mul
                         (real_div (real_abs (vector_norm z))
                         (real_abs
                         (real_sub (real_of_num 1) (vector_norm z))))
                        (vector_norm (complex_pow z x))) [109]
                    proof
                      assume num_coprime (d,n) [110];
                      x MOD n < n [111]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_SIMP_TAC [DIVISION; LE_1]),6,5,4,3,9,8,69,81,83,108,107,110;
                      1 <= n - x MOD n [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "m < r ==> 1 <= r - m"))),6,5,4,3,9,8,69,81,83,108,107,110,111;
                      real_le (real_of_num 0) (vector_norm z) /\
                      real_le (vector_norm z) (real_of_num 1) /\
                      1 <= n - x MOD n [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; NORM_POS_LE]),6,5,4,3,9,8,69,81,83,108,107,110,112;
                      real_le (real_pow (vector_norm z) (n - x MOD n))
                      (real_pow (vector_norm z) 1) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO_INV),6,5,4,3,9,8,69,81,83,108,107,110,113;
                      real_le (real_pow (vector_norm z) (n - x MOD n))
                      (vector_norm z) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1]),6,5,4,3,9,8,69,81,83,108,107,110,114;
                      real_le
                      (vector_norm (complex_pow z (n - x MOD n)))
                      (vector_norm z) [116]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_POW]),6,5,4,3,9,8,69,81,83,108,107,110,115;
                      ~(vector_norm z = (real_of_num 1)) [117]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_REFL]),6,5,4,3,9,8,69,81,83,108,107,110;
                      real_le (real_of_num 0) (vector_norm z) /\
                      real_le (vector_norm z) (real_of_num 1) /\
                      1 <= n [118]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_LE; NORM_POS_LE]),6,5,4,3,9,8,69,81,83,108,107,110;
                      real_le (real_pow (vector_norm z) n)
                      (real_pow (vector_norm z) 1) [119]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO_INV),6,5,4,3,9,8,69,81,83,108,107,110,118;
                      real_le (real_pow (vector_norm z) n)
                      (vector_norm z) [120]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1]),6,5,4,3,9,8,69,81,83,108,107,110,119;
                      vector_norm (Cx (real_of_num 1)) =
                      (real_of_num 1) /\
                      real_lt (vector_norm z) (real_of_num 1) /\
                      real_le (vector_norm (complex_pow z n))
                      (vector_norm z) [121]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COMPLEX_NORM_NUM; COMPLEX_NORM_POW]),6,5,4,3,9,8,69,81,83,108,107,110,120;
                      real_le
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))) [122]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH
     (parse_term
        "norm(w) = &1 /\\ norm(z) < &1 /\\ norm(zn) <= norm(z)\n        ==> abs(&1 - norm(z)) <= norm(w - zn)"))),6,5,4,3,9,8,69,81,83,108,107,110,121;
                      ~(vector_norm z = (real_of_num 1)) /\
                      real_le
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))) [123]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,69,81,83,108,107,110,117,122;
                      real_lt (real_of_num 0)
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z))) /\
                      real_le
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))) [124]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 < abs(x - a) <=> ~(a = x)")]),6,5,4,3,9,8,69,81,83,108,107,110,123;
                      real_le
                      (real_inv
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))
                      (real_inv
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))) [125]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),6,5,4,3,9,8,69,81,83,108,107,110,124;
                      real_le
                      (vector_norm (complex_pow z (n - x MOD n)))
                      (vector_norm z) /\
                      real_le
                      (real_inv
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))
                      (real_inv
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))) [126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,69,81,83,108,107,110,116,125;
                      real_le (real_of_num 0)
                      (vector_norm (complex_pow z (n - x MOD n))) /\
                      real_le
                      (vector_norm (complex_pow z (n - x MOD n)))
                      (vector_norm z) /\
                      real_le (real_of_num 0)
                      (real_inv
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n)))) /\
                      real_le
                      (real_inv
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))
                      (real_inv
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))) [127]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (SIMP_TAC [NORM_POS_LE; REAL_LE_INV_EQ]),6,5,4,3,9,8,69,81,83,108,107,110,126;
                      real_le
                      (real_mul
                       (vector_norm (complex_pow z (n - x MOD n)))
                      (real_inv
                      (vector_norm
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n)))))
                      (real_mul (vector_norm z)
                      (real_inv
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z))))) [128]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),6,5,4,3,9,8,69,81,83,108,107,110,127;
                      real_le
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))
                      (real_div (vector_norm z)
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))) [129]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (SIMP_TAC [complex_div; real_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV]),6,5,4,3,9,8,69,81,83,108,107,110,128;
                      real_le (real_of_num 0)
                      (vector_norm (complex_pow z x)) /\
                      real_le
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))
                      (real_div (vector_norm z)
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z)))) [130]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_POS_LE]),6,5,4,3,9,8,69,81,83,108,107,110,129;
                      real_le
                      (real_mul (vector_norm (complex_pow z x))
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n)))))
                      (real_mul (vector_norm (complex_pow z x))
                      (real_div (vector_norm z)
                      (real_abs
                      (real_sub (real_of_num 1) (vector_norm z))))) [131]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,3,9,8,69,81,83,108,107,110,130;
                      real_le
                      (real_mul (vector_norm (complex_pow z x))
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n)))))
                      (real_mul
                       (real_div (vector_norm z)
                       (real_abs
                       (real_sub (real_of_num 1) (vector_norm z))))
                      (vector_norm (complex_pow z x))) [132]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM]),6,5,4,3,9,8,69,81,83,108,107,110,131;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_MUL_LZERO;
  REAL_MUL_RZERO;
  REAL_LE_DIV;
  REAL_ABS_POS;
  NORM_POS_LE;
  REAL_LE_MUL;
  REAL_MUL_LID;
  REAL_ABS_NORM]),6,5,4,3,9,8,69,81,83,108,107,110,132;
                    ~num_coprime (d,n)
                    ==> real_le
                        (real_mul (vector_norm (complex_pow z x))
                        (real_mul (real_of_num 0)
                        (vector_norm
                        (complex_div (complex_pow z (n - x MOD n))
                        (vector_sub (Cx (real_of_num 1))
                        (complex_pow z n))))))
                        (real_mul
                         (real_div (real_abs (vector_norm z))
                         (real_abs
                         (real_sub (real_of_num 1) (vector_norm z))))
                        (vector_norm (complex_pow z x))) [133]
                    proof
                      assume ~num_coprime (d,n) [134];
                    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_MUL_LZERO;
  REAL_MUL_RZERO;
  REAL_LE_DIV;
  REAL_ABS_POS;
  NORM_POS_LE;
  REAL_LE_MUL;
  REAL_MUL_LID;
  REAL_ABS_NORM]),6,5,4,3,9,8,69,81,83,108,107,134;
                    real_le
                    (real_mul (vector_norm (complex_pow z x))
                    (real_mul
                     (if num_coprime (d,n)
                      then (real_of_num 1)
                      else (real_of_num 0))
                    (vector_norm
                    (complex_div (complex_pow z (n - x MOD n))
                    (vector_sub (Cx (real_of_num 1)) (complex_pow z n))))))
                    (real_mul
                     (real_div (real_abs (vector_norm z))
                     (real_abs
                     (real_sub (real_of_num 1) (vector_norm z))))
                    (vector_norm (complex_pow z x))) [135]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,9,8,69,81,83,108,107,109,133;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""; ""; ""] 1 (FIRST_ASSUM (fun t -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM t])),6,5,4,3,9,8,69,81,83,108,107,135;
                  1 <= n /\ n <= x
                  ==> real_le
                      (real_mul (vector_norm (complex_pow z x))
                      (real_mul (vector_norm (c n))
                      (vector_norm
                      (complex_div (complex_pow z (n - x MOD n))
                      (vector_sub (Cx (real_of_num 1))
                      (complex_pow z n))))))
                      (real_mul
                       (real_div (real_abs (vector_norm z))
                       (real_abs
                       (real_sub (real_of_num 1) (vector_norm z))))
                      (vector_norm (complex_pow z x))) [136]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (STRIP_TAC),6,5,4,3,9,8,69,81,83,106;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [IN_NUMSEG]),6,5,4,3,9,8,69,81,83,136;
                !x'.
                    x' IN 1..x
                    ==> real_le
                        (real_mul (vector_norm (complex_pow z x))
                        (real_mul (vector_norm (c x'))
                        (vector_norm
                        (complex_div (complex_pow z (x' - x MOD x'))
                        (vector_sub (Cx (real_of_num 1))
                        (complex_pow z x'))))))
                        (real_mul
                         (real_div (real_abs (vector_norm z))
                         (real_abs
                         (real_sub (real_of_num 1) (vector_norm z))))
                        (vector_norm (complex_pow z x))) [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (X_GEN_TAC (parse_term "n:num")),6,5,4,3,9,8,69,81,83,105;
                FINITE (1..x) /\
                (!x'.
                     x' IN 1..x
                     ==> real_le
                         ((\a.
                               real_mul (vector_norm (complex_pow z x))
                               (real_mul (vector_norm (c a))
                               (vector_norm
                               (complex_div
                                (complex_pow z (a - x MOD a))
                               (vector_sub (Cx (real_of_num 1))
                               (complex_pow z a))))))
                         x')
                         (real_mul
                          (real_div (real_abs (vector_norm z))
                          (real_abs
                          (real_sub (real_of_num 1) (vector_norm z))))
                         (vector_norm (complex_pow z x)))) [138]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [FINITE_NUMSEG])),6,5,4,3,9,8,69,81,83,137;
                real_le
                (sum (1..x)
                (\a.
                     real_mul (vector_norm (complex_pow z x))
                     (real_mul (vector_norm (c a))
                     (vector_norm
                     (complex_div (complex_pow z (a - x MOD a))
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z a)))))))
                (real_mul (real_of_num (CARD (1..x)))
                (real_mul
                 (real_div (real_abs (vector_norm z))
                 (real_abs (real_sub (real_of_num 1) (vector_norm z))))
                (vector_norm (complex_pow z x)))) [139]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC SUM_BOUND),6,5,4,3,9,8,69,81,83,138;
                real_le
                (sum (1..x)
                (\a.
                     real_mul (vector_norm (complex_pow z x))
                     (real_mul (vector_norm (c a))
                     (vector_norm
                     (complex_div (complex_pow z (a - x MOD a))
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z a)))))))
                (real_mul (real_of_num x)
                (real_mul
                 (real_div (real_abs (vector_norm z))
                 (real_abs (real_sub (real_of_num 1) (vector_norm z))))
                (vector_norm (complex_pow z x)))) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV)
  [GSYM CARD_NUMSEG_1]),6,5,4,3,9,8,69,81,83,139;
                real_le
                (sum (1..x)
                (\a.
                     real_mul (vector_norm (complex_pow z x))
                     (real_mul (vector_norm (c a))
                     (vector_norm
                     (complex_div (complex_pow z (a - x MOD a))
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z a)))))))
                (real_mul
                 (real_div (real_abs (vector_norm z))
                 (real_abs (real_sub (real_of_num 1) (vector_norm z))))
                (real_mul (real_of_num x)
                (vector_norm (complex_pow z x)))) [141]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_ARITH (parse_term "a * &x * b = &x * a * b")]),6,5,4,3,9,8,69,81,83,140;
                FINITE (1..x) /\
                real_le
                (sum (1..x)
                (\a.
                     vector_norm
                     ((\n.
                           complex_mul (complex_pow z x)
                           (complex_mul (c n)
                           (complex_div (complex_pow z (n - x MOD n))
                           (vector_sub (Cx (real_of_num 1))
                           (complex_pow z n)))))
                     a)))
                (vector_norm
                (complex_mul
                 (Cx
                 (real_div (vector_norm z)
                 (real_sub (real_of_num 1) (vector_norm z))))
                (complex_mul (Cx (real_of_num x)) (complex_pow z x)))) [142] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC
  [FINITE_NUMSEG;
  COMPLEX_NORM_MUL;
  COMPLEX_NORM_CX;
  REAL_ABS_DIV;
  REAL_ABS_NUM])),6,5,4,3,9,8,69,81,83,141;
                real_le
                (vector_norm
                (vsum (1..x)
                (\n.
                     complex_mul (complex_pow z x)
                     (complex_mul (c n)
                     (complex_div (complex_pow z (n - x MOD n))
                     (vector_sub (Cx (real_of_num 1))
                     (complex_pow z n)))))))
                (vector_norm
                (complex_mul
                 (Cx
                 (real_div (vector_norm z)
                 (real_sub (real_of_num 1) (vector_norm z))))
                (complex_mul (Cx (real_of_num x)) (complex_pow z x)))) [143]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC VSUM_NORM_TRIANGLE),6,5,4,3,9,8,69,81,83,142;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [])),6,5,4,3,9,8,69,81,83,143;
              eventually
              (\x.
                   real_le
                   (vector_norm
                   ((\x.
                         vsum (1..x)
                         (\n.
                              complex_mul (complex_pow z x)
                              (complex_mul (c n)
                              (complex_div
                               (complex_pow z (n - x MOD n))
                              (vector_sub (Cx (real_of_num 1))
                              (complex_pow z n))))))
                   x))
                   (vector_norm
                   ((\x.
                         complex_mul
                         (Cx
                         (real_div (vector_norm z)
                         (real_sub (real_of_num 1) (vector_norm z))))
                         (complex_mul (Cx (real_of_num x))
                         (complex_pow z x)))
                   x)))
              sequentially [144]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY)),6,5,4,3,9,8,69,81,83,104;
              ((\x. complex_mul (Cx (real_of_num x)) (complex_pow z x)) -->
               Cx (real_of_num 0))
              sequentially [145]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; "*"; ""] (ASM_SIMP_TAC [LIM_N_TIMES_POWN]),6,5,4,3,9,8,69,81,83;
              ((\x.
                    complex_mul
                    (Cx
                    (real_div (vector_norm z)
                    (real_sub (real_of_num 1) (vector_norm z))))
                    (complex_mul (Cx (real_of_num x))
                    (complex_pow z x))) -->
               Cx (real_of_num 0))
              sequentially [146]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL),6,5,4,3,9,8,69,81,83,145;
              eventually
              (\x.
                   real_le
                   (vector_norm
                   ((\x.
                         vsum (1..x)
                         (\n.
                              complex_mul (complex_pow z x)
                              (complex_mul (c n)
                              (complex_div
                               (complex_pow z (n - x MOD n))
                              (vector_sub (Cx (real_of_num 1))
                              (complex_pow z n))))))
                   x))
                   (vector_norm
                   ((\x.
                         complex_mul
                         (Cx
                         (real_div (vector_norm z)
                         (real_sub (real_of_num 1) (vector_norm z))))
                         (complex_mul (Cx (real_of_num x))
                         (complex_pow z x)))
                   x)))
              sequentially /\
              ((\x.
                    complex_mul
                    (Cx
                    (real_div (vector_norm z)
                    (real_sub (real_of_num 1) (vector_norm z))))
                    (complex_mul (Cx (real_of_num x))
                    (complex_pow z x))) -->
               Cx (real_of_num 0))
              sequentially [147]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 2 (CONJ_TAC)),6,5,4,3,9,8,69,81,83,144,146;
              ?g.
                  eventually
                  (\x.
                       real_le
                       (vector_norm
                       ((\x.
                             vsum (1..x)
                             (\n.
                                  complex_mul (complex_pow z x)
                                  (complex_mul (c n)
                                  (complex_div
                                   (complex_pow z (n - x MOD n))
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow z n))))))
                       x))
                       (vector_norm (g x)))
                  sequentially /\
                  (g --> Cx (real_of_num 0)) sequentially [148]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (EXISTS_TAC (parse_term "\\x. Cx(norm(z) / (&1 - norm z)) * Cx(&x) * z pow x"))),6,5,4,3,9,8,69,81,83,147;
              ((\x.
                    vsum (1..x)
                    (\n.
                         complex_mul (complex_pow z x)
                         (complex_mul (c n)
                         (complex_div (complex_pow z (n - x MOD n))
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z n)))))) -->
               Cx (real_of_num 0))
              sequentially [149]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX),6,5,4,3,9,8,69,81,83,148;
              ((\x.
                    vsum (1..x)
                    (\n.
                         complex_mul (complex_pow z x)
                         (complex_mul (c n)
                         (complex_div (complex_pow z (n - x MOD n))
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z n)))))) -->
               vec 0)
              sequentially [150]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [COMPLEX_VEC_0]),6,5,4,3,9,8,69,81,83,149;
              eventually
              (\x.
                   (\x.
                        vsum (1..x)
                        (\n.
                             complex_mul (complex_pow z x)
                             (complex_mul (c n)
                             (complex_div (complex_pow z (n - x MOD n))
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z n))))))
                   x =
                   (\x.
                        vsum (1..x)
                        (\x'.
                             complex_mul (c x')
                             (complex_mul
                              (complex_pow z (x' * SUC (x DIV x')))
                             (complex_inv
                             (vector_sub (Cx (real_of_num 1))
                             (complex_pow z x'))))))
                   x)
              sequentially /\
              ((\x.
                    vsum (1..x)
                    (\n.
                         complex_mul (complex_pow z x)
                         (complex_mul (c n)
                         (complex_div (complex_pow z (n - x MOD n))
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z n)))))) -->
               vec 0)
              sequentially [151]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 2 (CONJ_TAC)),6,5,4,3,9,8,69,81,83,103,150;
              ?f.
                  eventually
                  (\x.
                       f x =
                       (\x.
                            vsum (1..x)
                            (\x'.
                                 complex_mul (c x')
                                 (complex_mul
                                  (complex_pow z (x' * SUC (x DIV x')))
                                 (complex_inv
                                 (vector_sub (Cx (real_of_num 1))
                                 (complex_pow z x'))))))
                       x)
                  sequentially /\
                  (f --> vec 0) sequentially [152]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x. vsum (1..x)\n                       (\\n. z pow x * c n *\n                            z pow (n - x MOD n) / (Cx(&1) - z pow n))"))),6,5,4,3,9,8,69,81,83,151;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (complex_mul
                          (complex_pow z (x' * SUC (x DIV x')))
                         (complex_inv
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z x')))))) -->
               vec 0)
              sequentially [153]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY),6,5,4,3,9,8,69,81,83,152;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (complex_mul
                          (complex_pow (complex_pow z x')
                          (SUC (x DIV x')))
                         (complex_inv
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z x')))))) -->
               vec 0)
              sequentially [154]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (SIMP_TAC [COMPLEX_POW_POW]),6,5,4,3,9,8,69,81,83,153;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_mul (complex_pow z x')
                          (complex_inv
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x'))))
                         (complex_mul
                          (vector_sub (complex_pow z x')
                          (complex_pow (complex_pow z x')
                          (SUC (x DIV x'))))
                         (complex_inv
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z x'))))))) -->
               vec 0)
              sequentially [155]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [COMPLEX_RING (parse_term "(zx * i - (zx - w) * i) = w * i")]),6,5,4,3,9,8,69,81,83,154;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (complex_div
                          (vector_sub
                           (complex_pow (complex_pow z x') 1)
                          (complex_pow (complex_pow z x')
                          (SUC (x DIV x'))))
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z x')))))) -->
               vec 0)
              sequentially [156]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [COMPLEX_POW_1; complex_div]),6,5,4,3,9,8,69,81,83,155;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (if complex_pow z x' = Cx (real_of_num 1)
                          then Cx (real_of_num ((x DIV x' + 1) - 1))
                          else complex_div
                               (vector_sub
                                (complex_pow (complex_pow z x') 1)
                               (complex_pow (complex_pow z x')
                               (SUC (x DIV x'))))
                               (vector_sub (Cx (real_of_num 1))
                               (complex_pow z x')))))) -->
               vec 0)
              sequentially [157] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 2 (SUBGOAL_THEN (parse_term "!k. 1 <= k ==> ~(z pow k = Cx(&1))")
  (fun th -> SIMP_TAC [th])),6,5,4,3,9,8,69,81,83,84,156;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (if x < x'
                          then Cx (real_of_num 0)
                          else if complex_pow z x' = Cx (real_of_num 1)
                               then Cx
                                    (real_of_num ((x DIV x' + 1) - 1))
                               else complex_div
                                    (vector_sub
                                     (complex_pow (complex_pow z x') 1)
                                    (complex_pow (complex_pow z x')
                                    (SUC (x DIV x'))))
                                    (vector_sub (Cx (real_of_num 1))
                                    (complex_pow z x')))))) -->
               vec 0)
              sequentially [158]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (SIMP_TAC [GSYM NOT_LE]),6,5,4,3,9,8,69,81,83,157;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (if x DIV x' = 0
                          then Cx (real_of_num 0)
                          else if complex_pow z x' = Cx (real_of_num 1)
                               then Cx
                                    (real_of_num ((x DIV x' + 1) - 1))
                               else complex_div
                                    (vector_sub
                                     (complex_pow (complex_pow z x') 1)
                                    (complex_pow (complex_pow z x')
                                    (SUC (x DIV x'))))
                                    (vector_sub (Cx (real_of_num 1))
                                    (complex_pow z x')))))) -->
               vec 0)
              sequentially [159]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (SIMP_TAC [DIV_EQ_0; LE_1]),6,5,4,3,9,8,69,81,83,158;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (vsum (1..x DIV x')
                         (\k. complex_pow (complex_pow z x') k))))) -->
               vec 0)
              sequentially [160]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [VSUM_GP; ARITH_RULE (parse_term "n < 1 <=> n = 0")]),6,5,4,3,9,8,69,81,83,159;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (vsum (1..x DIV x')
                         (\k. complex_pow z (x' * k)))))) -->
               vec 0)
              sequentially [161]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [GSYM COMPLEX_POW_POW]),6,5,4,3,9,8,69,81,83,160;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         complex_mul (c x')
                         (vector_sub
                          (complex_div (complex_pow z x')
                          (vector_sub (Cx (real_of_num 1))
                          (complex_pow z x')))
                         (vsum (1..x DIV x')
                         (\k. complex_pow z (k * x')))))) -->
               vec 0)
              sequentially [162]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),6,5,4,3,9,8,69,81,83,161;
              ((\x.
                    vsum (1..x)
                    (\x'.
                         vector_sub
                         (complex_mul (c x')
                         (complex_div (complex_pow z x')
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z x'))))
                         (complex_mul (c x')
                         (vsum (1..x DIV x')
                         (\k. complex_pow z (k * x')))))) -->
               vec 0)
              sequentially [163]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [GSYM COMPLEX_SUB_LDISTRIB]),6,5,4,3,9,8,69,81,83,162;
              ((\x.
                    vector_sub
                    ((\n.
                          vsum (1..n)
                          (\n.
                               complex_mul (c n)
                               (complex_div (complex_pow z n)
                               (vector_sub (Cx (real_of_num 1))
                               (complex_pow z n)))))
                    x)
                    ((\n.
                          vsum (1..n)
                          (\n'.
                               complex_mul (c n')
                               (vsum (1..n DIV n')
                               (\k. complex_pow z (k * n')))))
                    x)) -->
               vec 0)
              sequentially [164]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (SIMP_TAC [GSYM VSUM_SUB; FINITE_NUMSEG])),6,5,4,3,9,8,69,81,83,163;
              ((\n.
                    vsum (1..n)
                    (\n.
                         complex_mul (c n)
                         (complex_div (complex_pow z n)
                         (vector_sub (Cx (real_of_num 1))
                         (complex_pow z n))))) -->
               f z)
              sequentially
              ==> ((\n.
                        vsum (1..n)
                        (\n'.
                             complex_mul (c n')
                             (vsum (1..n DIV n')
                             (\k. complex_pow z (k * n'))))) -->
                   f z)
                  sequentially [165]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),6,5,4,3,9,8,69,81,83,164;
              ((\(n:num).
                    (complex_mul:real^2->real^2->real^2)
                    ((c:num->real^2) (n:num))
                    ((complex_div:real^2->real^2->real^2)
                     ((complex_pow:real^2->num->real^2) (z:real^2)
                     (n:num))
                    ((vector_sub:real^2->real^2->real^2)
                     ((Cx:real->real^2) ((real_of_num:num->real) 1))
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (n:num))))) sums
               (f:real^2->real^2) (z:real^2))
              ((from:num->num->bool) 1)
              ==> ((\(n:num).
                        (vsum:(num->bool)->(num->real^2)->real^2)
                        (1..(n:num))
                        (\(n':num).
                             (vsum:(num->bool)->(num->real^2)->real^2)
                             (1..(n:num) DIV (n':num))
                             (\(k:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (n':num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  ((k:num) * (n':num)))))) -->
                   (f:real^2->real^2) (z:real^2))
                  (sequentially:(num)net) [166]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (SIMP_TAC [VSUM_COMPLEX_LMUL; FINITE_NUMSEG; sums; FROM_INTER_NUMSEG]),6,5,4,3,9,8,69,81,83,165;
              ((real_lt:real->real->bool)
               ((vector_norm:real^2->real) (z:real^2))
               ((real_of_num:num->real) 1)
               ==> ((\(n:num).
                         (complex_mul:real^2->real^2->real^2)
                         ((c:num->real^2) (n:num))
                         ((complex_div:real^2->real^2->real^2)
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))
                         ((vector_sub:real^2->real^2->real^2)
                          ((Cx:real->real^2)
                          ((real_of_num:num->real) 1))
                         ((complex_pow:real^2->num->real^2) (z:real^2)
                         (n:num))))) sums
                    (f:real^2->real^2) (z:real^2))
                   ((from:num->num->bool) 1))
              ==> ((\(n:num).
                        (vsum:(num->bool)->(num->real^2)->real^2)
                        (1..(n:num))
                        (\(n':num).
                             (vsum:(num->bool)->(num->real^2)->real^2)
                             (1..(n:num) DIV (n':num))
                             (\(k:num).
                                  (complex_mul:real^2->real^2->real^2)
                                  ((c:num->real^2) (n':num))
                                  ((complex_pow:real^2->num->real^2)
                                   (z:real^2)
                                  ((k:num) * (n':num)))))) -->
                   (f:real^2->real^2) (z:real^2))
                  (sequentially:(num)net) [167]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,69,81,83,166;
              ((\n.
                    vsum (1..n)
                    (\n'.
                         vsum (1..n DIV n')
                         (\k.
                              complex_mul (c n')
                              (complex_pow z (k * n'))))) -->
               f z)
              sequentially [168]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""] 1 (REMOVE_THEN "+" ((o) MP_TAC (SPEC (parse_term "z:complex")))),6,5,4,3,9,8,67,69,81,83,167;
              ((\n.
                    vsum (1..n)
                    (\n'.
                         vsum {d | num_divides d n'}
                         (\x. complex_mul (c x) (complex_pow z n')))) -->
               f z)
              sequentially [169]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""] 1 (REWRITE_TAC [VSUM_VSUM_DIVISORS]),6,5,4,3,9,8,67,69,81,83,168;
              ((\n.
                    vsum (1..n)
                    (\n.
                         complex_mul
                         (vsum {d | num_divides d n} (\d. c d))
                         (complex_pow z n))) -->
               f z)
              sequentially [170]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""] 1 (SIMP_TAC [GSYM VSUM_COMPLEX_RMUL; FINITE_DIVISORS; LE_1]),6,5,4,3,9,8,67,69,81,83,169;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""] 1 (REWRITE_TAC [sums; FROM_INTER_NUMSEG]),6,5,4,3,9,8,67,69,81,83,170;
            (!(z:real^2).
                 (real_lt:real->real->bool)
                 ((vector_norm:real^2->real) (z:real^2))
                 ((real_of_num:num->real) 1)
                 ==> ((\(n:num).
                           (complex_mul:real^2->real^2->real^2)
                           ((vsum:(num->bool)->(num->real^2)->real^2)
                            {(d:num) | (num_divides:num->num->bool)
                                       (d:num)
                                       (n:num)}
                           (\(d:num). (c:num->real^2) (d:num)))
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (n:num))) sums
                      (f:real^2->real^2) (z:real^2))
                     ((from:num->num->bool) 1))
            ==> (F:bool) [171]
            proof
              assume !(z:real^2).
                         (real_lt:real->real->bool)
                         ((vector_norm:real^2->real) (z:real^2))
                         ((real_of_num:num->real) 1)
                         ==> ((\(n:num).
                                   (complex_mul:real^2->real^2->real^2)
                                   ((vsum:(num->bool)->(num->real^2)->real^2)
                                    {(d:num) | (num_divides:num->num->bool)
                                               (d:num)
                                               (n:num)}
                                   (\(d:num). (c:num->real^2) (d:num)))
                                   ((complex_pow:real^2->num->real^2)
                                    (z:real^2)
                                   (n:num))) sums
                              (f:real^2->real^2) (z:real^2))
                             ((from:num->num->bool) 1) [172];
              !B.
                  (!x.
                       real_le (real_of_num 0) x /\
                       real_lt x (real_of_num 1)
                       ==> real_le (vector_norm (f (Cx x))) B)
                  ==> real_lt (real_of_num 0) B
                  ==> F [173]
              proof
                let B be real;
                assume !x.
                           real_le (real_of_num 0) x /\
                           real_lt x (real_of_num 1)
                           ==> real_le (vector_norm (f (Cx x))) B [174];
                assume real_lt (real_of_num 0) B [175];
                !p. num_divides p d ==> prime p ==> F [176]
                proof
                  let p be num;
                  assume num_divides p d [177];
                  assume prime p [178];
                  !N.
                      real_le
                      (real_mul (real_of_num 2)
                      (real_add B (real_of_num 1)))
                      (real_of_num N)
                      ==> F [179]
                  proof
                    let N be num;
                    assume real_le
                           (real_mul (real_of_num 2)
                           (real_add B (real_of_num 1)))
                           (real_of_num N) [180];
                    real_lt (real_of_num 0) (real_of_num N) [181]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180;
                    0 < N [182]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LT]),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,181;
                    0 < N ==> F [183]
                    proof
                      assume 0 < N [184];
                      !t.
                          real_sub (real_of_num 1)
                          (real_div (real_inv (real_of_num (p EXP N)))
                          (real_of_num 2)) =
                          t
                          ==> F [185]
                      proof
                        let t be real;
                        assume real_sub (real_of_num 1)
                               (real_div
                                (real_inv (real_of_num (p EXP N)))
                               (real_of_num 2)) =
                               t [186];
                        real_lt (real_of_num 0)
                        (real_inv (real_of_num (p EXP N))) /\
                        real_le (real_inv (real_of_num (p EXP N)))
                        (real_of_num 1) [187] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_INV_LE_1;
  REAL_LT_INV_EQ;
  REAL_OF_NUM_LE;
  REAL_OF_NUM_LT;
  LE_1;
  EXP_EQ_0;
  PRIME_IMP_NZ]),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,186;
                        real_le (real_of_num 0)
                        (real_sub (real_of_num 1)
                        (real_div (real_inv (real_of_num (p EXP N)))
                        (real_of_num 2))) /\
                        real_lt
                        (real_sub (real_of_num 1)
                        (real_div (real_inv (real_of_num (p EXP N)))
                        (real_of_num 2)))
                        (real_of_num 1) [188]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 < y /\\ y <= &1 ==> &0 <= &1 - y / &2 /\\ &1 - y / &2 < &1"))),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,186,187;
                        real_le (real_of_num 0) t /\
                        real_lt t (real_of_num 1) [189]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "t"),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,186,188;
                        real_lt t (real_of_num 1)
                        ==> real_le (real_of_num 0) t
                        ==> F [190]
                        proof
                          assume real_lt t (real_of_num 1) [191];
                          assume real_le (real_of_num 0) t [192];
                          real_lt (real_abs t) (real_of_num 1) [193]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,175,174,178,177,180,184,186,192,191;
                          (real_le:real->real->bool)
                          ((vector_norm:real^2->real)
                          ((f:real^2->real^2)
                          ((Cx:real->real^2) (t:real))))
                          (B:real)
                          ==> ~((\(n:num).
                                     (complex_mul:real^2->real^2->real^2)
                                     ((vsum:(num->bool)->(num->real^2)->real^2)
                                      {(d:num) | (num_divides:num->num->bool)
                                                 (d:num)
                                                 (n:num)}
                                     (\(d:num).
                                          (c:num->real^2) (d:num)))
                                     ((complex_pow:real^2->num->real^2)
                                      ((Cx:real->real^2) (t:real))
                                     (n:num))) sums
                                (f:real^2->real^2)
                                ((Cx:real->real^2) (t:real)))
                               ((from:num->num->bool) 1) [194]
                          proof
                            assume real_le (vector_norm (f (Cx t))) B [195];
                            !M.
                                (!n.
                                     M <= n
                                     ==> real_lt
                                         (distance
                                         (vsum (1..n)
                                          (\n.
                                               complex_mul
                                               (vsum
                                                {d | num_divides d n}
                                               (\d. c d))
                                               (complex_pow (Cx t) n)),
                                          f (Cx t)))
                                         (real_of_num 1))
                                ==> F [196]
                            proof
                              let M be num;
                              M <= p EXP N + M + 1 /\
                              1 <= p EXP N + M + 1 /\
                              p EXP N <= p EXP N + M + 1 [197]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195;
                              ?n. M <= n /\ 1 <= n /\ p EXP N <= n [198]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP N + M + 1")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,197;
                              !n.
                                  p EXP N <= n
                                  ==> 1 <= n
                                  ==> M <= n
                                  ==> (!n.
                                           M <= n
                                           ==> real_lt
                                               (distance
                                               (vsum (1..n)
                                                (\n.
                                                     complex_mul
                                                     (vsum
                                                      {d | num_divides
                                                           d
                                                           n}
                                                     (\d. c d))
                                                     (complex_pow
                                                      (Cx t)
                                                     n)),
                                                f (Cx t)))
                                               (real_of_num 1))
                                  ==> F [199]
                              proof
                                let n be num;
                                assume p EXP N <= n [200];
                                assume 1 <= n [201];
                                assume M <= n [202];
                                !x y.
                                    x IN 0..N /\
                                    y IN 0..N /\
                                    (if p = 0
                                     then (x = 0) = y = 0
                                     else p = 1 \/ x = y)
                                    ==> x = y [203]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0; PRIME_1]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200;
                                !x y.
                                    x IN 0..N /\
                                    y IN 0..N /\
                                    (\k. p EXP k) x = (\k. p EXP k) y
                                    ==> x = y [204]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQ_EXP])),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,203;
                                real_le (real_add B (real_of_num 1))
                                (real_mul
                                 (real_add (real_of_num N)
                                 (real_of_num 1))
                                (real_mul (real_of_num 1)
                                (real_div (real_of_num 1)
                                (real_of_num 2)))) [205]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200;
                                real_le (real_add B (real_of_num 1))
                                (sum (0..N)
                                (\k.
                                     real_mul (real_of_num 1)
                                     (real_div (real_of_num 1)
                                     (real_of_num 2)))) [206]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_CONST_NUMSEG; SUB_0; GSYM REAL_OF_NUM_ADD]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,205;
                                !k.
                                    0 <= k /\ k <= N
                                    ==> real_le
                                        ((\k.
                                              real_mul (real_of_num 1)
                                              (real_div (real_of_num 1)
                                              (real_of_num 2)))
                                        k)
                                        ((\x.
                                              real_mul
                                              (Re
                                              (vsum
                                               {d | num_divides d
                                                    (p EXP x)}
                                              (\d. c d)))
                                              (real_pow t (p EXP x)))
                                        k) [207]
                                proof
                                  let k be num;
                                  k <= N
                                  ==> 0 <= k
                                  ==> real_le
                                      ((\k.
                                            real_mul (real_of_num 1)
                                            (real_div (real_of_num 1)
                                            (real_of_num 2)))
                                      k)
                                      ((\x.
                                            real_mul
                                            (Re
                                            (vsum
                                             {d | num_divides d
                                                  (p EXP x)}
                                            (\d. c d)))
                                            (real_pow t (p EXP x)))
                                      k) [208]
                                  proof
                                    assume k <= N [209];
                                    assume 0 <= k [210];
                                    (dirichlet_character d c /\
                                     prime p /\
                                     num_divides p d
                                     ==> vsum
                                         {m | num_divides m (p EXP k)}
                                         c =
                                         Cx (real_of_num 1))
                                    ==> real_le (real_of_num 1)
                                        (Re
                                        (vsum
                                         {d | num_divides d (p EXP k)}
                                        (\d. c d))) [211]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ETA_AX; RE_CX; REAL_LE_REFL]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209;
                                    real_le (real_of_num 1)
                                    (Re
                                    (vsum {d | num_divides d (p EXP k)}
                                    (\d. c d))) [212]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "d:num";
     parse_term "c:num->complex";
     parse_term "p:num";
     parse_term "k:num"] DIRICHLET_CHARACTER_DIVISORSUM_EQ_1)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,211;
                                    ~(p EXP N * 2 = 0) [213]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [EXP_EQ_0; MULT_EQ_0; ARITH; PRIME_IMP_NZ]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209;
                                    real_le (real_of_num 1)
                                    (real_of_num (p EXP N * 2)) [214]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,213;
                                    real_le
                                    (real_inv
                                    (real_of_num (p EXP N * 2)))
                                    (real_of_num 1) [215]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INV_LE_1),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,214;
                                    real_le (real_of_num 0)
                                    (real_inv
                                    (real_of_num (p EXP N * 2))) /\
                                    real_le
                                    (real_inv
                                    (real_of_num (p EXP N * 2)))
                                    (real_of_num 1) [216]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,215;
                                    real_le (real_of_num 0)
                                    (real_div
                                     (real_inv (real_of_num (p EXP N)))
                                    (real_of_num 2)) /\
                                    real_le
                                    (real_div
                                     (real_inv (real_of_num (p EXP N)))
                                    (real_of_num 2))
                                    (real_of_num 1) [217]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_INV_MUL; REAL_OF_NUM_MUL]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,216;
                                    if p = 0
                                     then k = 0 ==> N = 0
                                     else T [218]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209;
                                    real_le (real_of_num (p EXP k))
                                    (real_mul (real_of_num 1)
                                    (real_of_num (p EXP N))) [219]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LID; REAL_OF_NUM_LE; LE_EXP]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,218;
                                    real_le
                                    (real_mul (real_of_num (p EXP k))
                                    (real_inv (real_of_num (p EXP N))))
                                    (real_of_num 1) [220]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM real_div;
  REAL_LE_LDIV_EQ;
  REAL_OF_NUM_LT;
  LE_1;
  EXP_EQ_0;
  PRIME_IMP_NZ]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,219;
                                    real_le
                                    (real_div (real_of_num 1)
                                    (real_of_num 2))
                                    (real_sub (real_of_num 1)
                                    (real_mul (real_of_num (p EXP k))
                                    (real_div
                                     (real_inv (real_of_num (p EXP N)))
                                    (real_of_num 2)))) [221]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x * y <= &1 ==> &1 / &2 <= &1 - x * y / &2"))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,220;
                                    real_le
                                    (real_sub (real_of_num 1)
                                    (real_mul (real_of_num (p EXP k))
                                    (real_div
                                     (real_inv (real_of_num (p EXP N)))
                                    (real_of_num 2))))
                                    (real_pow t (p EXP k))
                                    ==> real_le
                                        (real_div (real_of_num 1)
                                        (real_of_num 2))
                                        (real_pow t (p EXP k)) [222]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "b <= a ==> a <= x ==> b <= x"))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,221;
                                    (real_le (real_of_num 0)
                                     (real_div
                                      (real_inv
                                      (real_of_num (p EXP N)))
                                     (real_of_num 2)) /\
                                     real_le
                                     (real_div
                                      (real_inv
                                      (real_of_num (p EXP N)))
                                     (real_of_num 2))
                                     (real_of_num 1)
                                     ==> real_le
                                         (real_sub (real_of_num 1)
                                         (real_mul
                                          (real_of_num (p EXP k))
                                         (real_div
                                          (real_inv
                                          (real_of_num (p EXP N)))
                                         (real_of_num 2))))
                                         (real_pow t (p EXP k)))
                                    ==> real_le
                                        (real_div (real_of_num 1)
                                        (real_of_num 2))
                                        (real_pow t (p EXP k)) [223]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,217,222;
                                    (real_le (real_of_num 0)
                                     (real_div
                                      (real_inv
                                      (real_of_num (p EXP N)))
                                     (real_of_num 2)) /\
                                     real_le
                                     (real_div
                                      (real_inv
                                      (real_of_num (p EXP N)))
                                     (real_of_num 2))
                                     (real_of_num 1)
                                     ==> real_le
                                         (real_sub (real_of_num 1)
                                         (real_mul
                                          (real_of_num (p EXP k))
                                         (real_div
                                          (real_inv
                                          (real_of_num (p EXP N)))
                                         (real_of_num 2))))
                                         (real_pow
                                          (real_sub (real_of_num 1)
                                          (real_div
                                           (real_inv
                                           (real_of_num (p EXP N)))
                                          (real_of_num 2)))
                                         (p EXP k)))
                                    ==> real_le
                                        (real_div (real_of_num 1)
                                        (real_of_num 2))
                                        (real_pow t (p EXP k)) [224]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,223;
                                    real_le
                                    (real_div (real_of_num 1)
                                    (real_of_num 2))
                                    (real_pow t (p EXP k)) [225]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "inv(&(p EXP N)) / &2"; parse_term "p EXP k"] lemma)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,224;
                                    real_le (real_of_num 1)
                                    (Re
                                    (vsum {d | num_divides d (p EXP k)}
                                    (\d. c d))) /\
                                    real_le
                                    (real_div (real_of_num 1)
                                    (real_of_num 2))
                                    (real_pow t (p EXP k)) [226]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,212,225;
                                    real_le (real_of_num 0)
                                    (real_of_num 1) /\
                                    real_le (real_of_num 1)
                                    (Re
                                    (vsum {d | num_divides d (p EXP k)}
                                    (\d. c d))) /\
                                    real_le (real_of_num 0)
                                    (real_div (real_of_num 1)
                                    (real_of_num 2)) /\
                                    real_le
                                    (real_div (real_of_num 1)
                                    (real_of_num 2))
                                    (real_pow t (p EXP k)) [227]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,226;
                                    real_le
                                    (real_mul (real_of_num 1)
                                    (real_div (real_of_num 1)
                                    (real_of_num 2)))
                                    (real_mul
                                     (Re
                                     (vsum
                                      {d | num_divides d (p EXP k)}
                                     (\d. c d)))
                                    (real_pow t (p EXP k))) [228]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,227;
                                  qed
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,210,209,228;
                                qed
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,208;
                                !i.
                                    0 <= i /\ i <= N
                                    ==> real_le
                                        ((\k.
                                              real_mul (real_of_num 1)
                                              (real_div (real_of_num 1)
                                              (real_of_num 2)))
                                        i)
                                        ((\x.
                                              real_mul
                                              (Re
                                              (vsum
                                               {d | num_divides d
                                                    (p EXP x)}
                                              (\d. c d)))
                                              (real_pow t (p EXP x)))
                                        i) [229]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num"))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,207;
                                real_le
                                (sum (0..N)
                                (\k.
                                     real_mul (real_of_num 1)
                                     (real_div (real_of_num 1)
                                     (real_of_num 2))))
                                (sum (0..N)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum
                                      {d | num_divides d (p EXP x)}
                                     (\d. c d)))
                                     (real_pow t (p EXP x)))) [230]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,229;
                                real_le (real_add B (real_of_num 1))
                                (sum (0..N)
                                (\k.
                                     real_mul (real_of_num 1)
                                     (real_div (real_of_num 1)
                                     (real_of_num 2)))) /\
                                real_le
                                (sum (0..N)
                                (\k.
                                     real_mul (real_of_num 1)
                                     (real_div (real_of_num 1)
                                     (real_of_num 2))))
                                (sum (0..N)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum
                                      {d | num_divides d (p EXP x)}
                                     (\d. c d)))
                                     (real_pow t (p EXP x)))) [231]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,206,230;
                                ?y.
                                    real_le
                                    (real_add B (real_of_num 1))
                                    y /\
                                    real_le y
                                    (sum (0..N)
                                    (\x.
                                         real_mul
                                         (Re
                                         (vsum
                                          {d | num_divides d (p EXP x)}
                                         (\d. c d)))
                                         (real_pow t (p EXP x)))) [232]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum (0..N) (\\k. &1 * &1 / &2)")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,231;
                                real_le (real_add B (real_of_num 1))
                                (sum (0..N)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum
                                      {d | num_divides d (p EXP x)}
                                     (\d. c d)))
                                     (real_pow t (p EXP x)))) [233]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,232;
                                real_le (real_add B (real_of_num 1))
                                (sum (0..N)
                                ((\x.
                                      real_mul
                                      (Re
                                      (vsum {d | num_divides d x}
                                      (\d. c d)))
                                      (real_pow t x)) o
                                 (\k. p EXP k))) [234]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,233;
                                sum (IMAGE (\k. p EXP k) (0..N))
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x)) =
                                sum (0..N)
                                ((\x.
                                      real_mul
                                      (Re
                                      (vsum {d | num_divides d x}
                                      (\d. c d)))
                                      (real_pow t x)) o
                                 (\k. p EXP k))
                                ==> real_le
                                    (real_add B (real_of_num 1))
                                    (sum (IMAGE (\k. p EXP k) (0..N))
                                    (\x.
                                         real_mul
                                         (Re
                                         (vsum {d | num_divides d x}
                                         (\d. c d)))
                                         (real_pow t x))) [235]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,234;
                                ((!x y.
                                      x IN 0..N /\
                                      y IN 0..N /\
                                      (\k. p EXP k) x = (\k. p EXP k) y
                                      ==> x = y)
                                 ==> sum (IMAGE (\k. p EXP k) (0..N))
                                     (\x.
                                          real_mul
                                          (Re
                                          (vsum {d | num_divides d x}
                                          (\d. c d)))
                                          (real_pow t x)) =
                                     sum (0..N)
                                     ((\x.
                                           real_mul
                                           (Re
                                           (vsum {d | num_divides d x}
                                           (\d. c d)))
                                           (real_pow t x)) o
                                      (\k. p EXP k)))
                                ==> real_le
                                    (real_add B (real_of_num 1))
                                    (sum (IMAGE (\k. p EXP k) (0..N))
                                    (\x.
                                         real_mul
                                         (Re
                                         (vsum {d | num_divides d x}
                                         (\d. c d)))
                                         (real_pow t x))) [236]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,204,235;
                                real_le (real_add B (real_of_num 1))
                                (sum (IMAGE (\k. p EXP k) (0..N))
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x))) [237]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) SUM_IMAGE)) rand) snd)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,236;
                                !k. 0 <= k /\ k <= N ==> p EXP k <= n [238]
                                proof
                                  let k be num;
                                  k <= N ==> 0 <= k ==> p EXP k <= n [239]
                                  proof
                                    assume k <= N [240];
                                    assume 0 <= k [241];
                                    p EXP k <= p EXP N /\ p EXP N <= n [242]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_EXP; PRIME_IMP_NZ]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,241,240;
                                    ?n'. p EXP k <= n' /\ n' <= n [243]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP N")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,241,240,242;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,241,240,243;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,239;
                                !x. 0 <= x /\ x <= N ==> p EXP x <= n [244]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,238;
                                !x.
                                    0 <= x /\ x <= N
                                    ==> ~(p EXP x = 0) /\ p EXP x <= n [245]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP_EQ_0; PRIME_IMP_NZ]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,244;
                                !x.
                                    0 <= x /\ x <= N
                                    ==> 1 <= p EXP x /\ p EXP x <= n [246]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,245;
                                (!n.
                                     ~(n = 0)
                                     ==> real_le (real_of_num 0)
                                         (Re
                                         (vsum {m | num_divides m n} c)))
                                ==> (!x.
                                         0 <= x /\ x <= N
                                         ==> 1 <= p EXP x /\
                                             p EXP x <= n) [247]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,246;
                                (!n.
                                     dirichlet_character d c /\
                                     (!n. real (c n)) /\
                                     ~(n = 0)
                                     ==> real_le (real_of_num 0)
                                         (Re
                                         (vsum {m | num_divides m n} c)))
                                ==> (!x.
                                         0 <= x /\ x <= N
                                         ==> 1 <= p EXP x /\
                                             p EXP x <= n) /\
                                    (!x.
                                         (1 <= x /\ x <= n) /\
                                         ~(x IN
                                           IMAGE (\k. p EXP k) (0..N))
                                         ==> real_le (real_of_num 0)
                                             (real_mul
                                              (Re
                                              (vsum
                                               {d | num_divides d x}
                                              (\d. c d)))
                                             (real_pow t x))) [248]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LE; REAL_LE_MUL; LE_1; ETA_AX]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,247;
                                (!x.
                                     0 <= x /\ x <= N
                                     ==> 1 <= p EXP x /\ p EXP x <= n) /\
                                (!x.
                                     (1 <= x /\ x <= n) /\
                                     ~(x IN IMAGE (\k. p EXP k) (0..N))
                                     ==> real_le (real_of_num 0)
                                         (real_mul
                                          (Re
                                          (vsum {d | num_divides d x}
                                          (\d. c d)))
                                         (real_pow t x))) [249]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "d:num"; parse_term "c:num->complex"]
     DIRICHLET_CHARACTER_DIVISORSUM_POS)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,248;
                                FINITE (1..n) /\
                                IMAGE (\k. p EXP k) (0..N) SUBSET 1..n /\
                                (!x.
                                     x IN
                                     (1..n) DIFF
                                     IMAGE (\k. p EXP k) (0..N)
                                     ==> real_le (real_of_num 0)
                                         ((\x.
                                               real_mul
                                               (Re
                                               (vsum
                                                {d | num_divides d x}
                                               (\d. c d)))
                                               (real_pow t x))
                                         x)) [250]
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [FINITE_NUMSEG; IN_NUMSEG; IN_DIFF; SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE])),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,249;
                                real_le
                                (sum (IMAGE (\k. p EXP k) (0..N))
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x)))
                                (sum (1..n)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x))) [251]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET_SIMPLE),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,250;
                                real_le (real_add B (real_of_num 1))
                                (sum (IMAGE (\k. p EXP k) (0..N))
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x))) /\
                                real_le
                                (sum (IMAGE (\k. p EXP k) (0..N))
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x)))
                                (sum (1..n)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x))) [252]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,237,251;
                                ?y.
                                    real_le
                                    (real_add B (real_of_num 1))
                                    y /\
                                    real_le y
                                    (sum (1..n)
                                    (\x.
                                         real_mul
                                         (Re
                                         (vsum {d | num_divides d x}
                                         (\d. c d)))
                                         (real_pow t x))) [253]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum (IMAGE (\\k. p EXP k) (0..N))\n                    (\\x. Re (vsum {d | d divides x} (\\d. c d)) * t pow x)")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,252;
                                real_le (real_add B (real_of_num 1))
                                (sum (1..n)
                                (\x.
                                     real_mul
                                     (Re
                                     (vsum {d | num_divides d x}
                                     (\d. c d)))
                                     (real_pow t x))) [254]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,253;
                                real_le (real_add B (real_of_num 1))
                                (Re
                                (vsum (1..n)
                                (\n.
                                     complex_mul
                                     (vsum {d | num_divides d n}
                                     (\d. c d))
                                     (complex_pow (Cx t) n)))) [255]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [RE_VSUM; FINITE_NUMSEG; RE_MUL_CX; GSYM CX_POW]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,254;
                                real_le (real_add B (real_of_num 1))
                                (Re
                                (vsum (1..n)
                                (\n.
                                     complex_mul
                                     (vsum {d | num_divides d n}
                                     (\d. c d))
                                     (complex_pow (Cx t) n)))) /\
                                real_le
                                (real_abs
                                (Re
                                (vsum (1..n)
                                (\n.
                                     complex_mul
                                     (vsum {d | num_divides d n}
                                     (\d. c d))
                                     (complex_pow (Cx t) n)))))
                                (vector_norm
                                (vsum (1..n)
                                (\n.
                                     complex_mul
                                     (vsum {d | num_divides d n}
                                     (\d. c d))
                                     (complex_pow (Cx t) n)))) [256]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_GE_RE_IM]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,255;
                                real_le (real_add B (real_of_num 1))
                                (vector_norm
                                (vsum (1..n)
                                (\n.
                                     complex_mul
                                     (vsum {d | num_divides d n}
                                     (\d. c d))
                                     (complex_pow (Cx t) n)))) [257]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "a <= Re z /\\ abs(Re z) <= norm z ==> a <= norm z"))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,256;
                                real_le (vector_norm (f (Cx t))) B
                                ==> ~real_lt
                                     (distance
                                     (vsum (1..n)
                                      (\n.
                                           complex_mul
                                           (vsum {d | num_divides d n}
                                           (\d. c d))
                                           (complex_pow (Cx t) n)),
                                      f (Cx t)))
                                     (real_of_num 1) [258]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (NORM_ARITH
     (parse_term "B + &1 <= norm(x) ==> norm(y) <= B ==> ~(dist(x,y) < &1)"))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,202,201,200,257;
                                ~real_lt
                                 (distance
                                 (vsum (1..n)
                                  (\n.
                                       complex_mul
                                       (vsum {d | num_divides d n}
                                       (\d. c d))
                                       (complex_pow (Cx t) n)),
                                  f (Cx t)))
                                 (real_of_num 1) [259]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "norm (f (Cx t):complex) <= B")),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,202,201,200,258;
                                (M <= n
                                 ==> real_lt
                                     (distance
                                     (vsum (1..n)
                                      (\n.
                                           complex_mul
                                           (vsum {d | num_divides d n}
                                           (\d. c d))
                                           (complex_pow (Cx t) n)),
                                      f (Cx t)))
                                     (real_of_num 1))
                                ==> F [260]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,202,201,200,259;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,202,201,200,260;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?n. M <= n /\\ 1 <= n /\\ p EXP N <= n")
  STRIP_ASSUME_TAC),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,198,199;
                            ~(?N.
                                  !n.
                                      N <= n
                                      ==> real_lt
                                          (distance
                                          (vsum (1..n)
                                           (\n.
                                                complex_mul
                                                (vsum
                                                 {d | num_divides d n}
                                                (\d. c d))
                                                (complex_pow (Cx t) n)),
                                           f (Cx t)))
                                          (real_of_num 1)) [261]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "M:num") MP_TAC)),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,196;
                            (real_lt (real_of_num 0) (real_of_num 1)
                             ==> (?N.
                                      !n.
                                          N <= n
                                          ==> real_lt
                                              (distance
                                              (vsum (1..n)
                                               (\n.
                                                    complex_mul
                                                    (vsum
                                                     {d | num_divides d
                                                          n}
                                                    (\d. c d))
                                                    (complex_pow (Cx t)
                                                    n)),
                                               f (Cx t)))
                                              (real_of_num 1)))
                            ==> F [262]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,261;
                            ~(!e.
                                  real_lt (real_of_num 0) e
                                  ==> (?N.
                                           !n.
                                               N <= n
                                               ==> real_lt
                                                   (distance
                                                   (vsum (1..n)
                                                    (\n.
                                                         complex_mul
                                                         (vsum
                                                          {d | 
                                                          num_divides d
                                                          n}
                                                         (\d. c d))
                                                         (complex_pow
                                                          (Cx t)
                                                         n)),
                                                    f (Cx t)))
                                                   e)) [263]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&1")))),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,262;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SERIES_FROM; LIM_SEQUENTIALLY]),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,195,263;
                          ((real_le:real->real->bool)
                           ((real_of_num:num->real) 0)
                           (t:real) /\
                           (real_lt:real->real->bool) (t:real)
                           ((real_of_num:num->real) 1)
                           ==> (real_le:real->real->bool)
                               ((vector_norm:real^2->real)
                               ((f:real^2->real^2)
                               ((Cx:real->real^2) (t:real))))
                               (B:real))
                          ==> ~((\(n:num).
                                     (complex_mul:real^2->real^2->real^2)
                                     ((vsum:(num->bool)->(num->real^2)->real^2)
                                      {(d:num) | (num_divides:num->num->bool)
                                                 (d:num)
                                                 (n:num)}
                                     (\(d:num).
                                          (c:num->real^2) (d:num)))
                                     ((complex_pow:real^2->num->real^2)
                                      ((Cx:real->real^2) (t:real))
                                     (n:num))) sums
                                (f:real^2->real^2)
                                ((Cx:real->real^2) (t:real)))
                               ((from:num->num->bool) 1) [264]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,67,69,81,175,178,177,180,184,186,192,191,194;
                          ~((\(n:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((vsum:(num->bool)->(num->real^2)->real^2)
                                  {(d:num) | (num_divides:num->num->bool)
                                             (d:num)
                                             (n:num)}
                                 (\(d:num). (c:num->real^2) (d:num)))
                                 ((complex_pow:real^2->num->real^2)
                                  ((Cx:real->real^2) (t:real))
                                 (n:num))) sums
                            (f:real^2->real^2)
                            ((Cx:real->real^2) (t:real)))
                           ((from:num->num->bool) 1) [265]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:real")))),6,5,4,3,9,8,67,69,81,175,174,178,177,180,184,186,192,191,264;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real) (t:real))
                          ((real_of_num:num->real) 1) /\
                          ~((\(n:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((vsum:(num->bool)->(num->real^2)->real^2)
                                  {(d:num) | (num_divides:num->num->bool)
                                             (d:num)
                                             (n:num)}
                                 (\(d:num). (c:num->real^2) (d:num)))
                                 ((complex_pow:real^2->num->real^2)
                                  ((Cx:real->real^2) (t:real))
                                 (n:num))) sums
                            (f:real^2->real^2)
                            ((Cx:real->real^2) (t:real)))
                           ((from:num->num->bool) 1) [266]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,175,174,178,177,180,184,186,192,191,193,265;
                          ((real_lt:real->real->bool)
                           ((vector_norm:real^2->real)
                           ((Cx:real->real^2) (t:real)))
                           ((real_of_num:num->real) 1)
                           ==> ((\(n:num).
                                     (complex_mul:real^2->real^2->real^2)
                                     ((vsum:(num->bool)->(num->real^2)->real^2)
                                      {(d:num) | (num_divides:num->num->bool)
                                                 (d:num)
                                                 (n:num)}
                                     (\(d:num).
                                          (c:num->real^2) (d:num)))
                                     ((complex_pow:real^2->num->real^2)
                                      ((Cx:real->real^2) (t:real))
                                     (n:num))) sums
                                (f:real^2->real^2)
                                ((Cx:real->real^2) (t:real)))
                               ((from:num->num->bool) 1))
                          ==> (F:bool) [267]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_CX; NOT_IMP]),6,5,4,3,9,8,67,69,81,175,174,178,177,180,184,186,192,191,266;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "+" ((o) MP_TAC (SPEC (parse_term "Cx t")))),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,186,192,191,267;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= t /\\ t < &1") STRIP_ASSUME_TAC),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,186,189,190;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "t = &1 - inv(&(p EXP N)) / &2")),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,184,185;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "0 < N") ASSUME_TAC),6,5,4,3,9,8,67,69,81,172,175,174,178,177,180,182,183;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] 1 (X_CHOOSE_TAC (parse_term "N:num")
  (SPEC (parse_term "&2 * (B + &1)") REAL_ARCH_SIMPLE)),6,5,4,3,9,8,67,69,81,172,175,174,178,177,179;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)
     (MATCH_MP PRIME_FACTOR))),6,5,4,3,9,8,67,69,81,172,175,174,176;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         real_le (real_of_num 0) x /\
                         real_lt x (real_of_num 1)
                         ==> real_le (vector_norm (f (Cx x))) b)) [268]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:real") STRIP_ASSUME_TAC)),6,5,4,3,9,8,67,69,81,172,173;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         real_le (real_of_num 0) x /\
                         real_lt (real_abs x) (real_of_num 1)
                         ==> real_le (vector_norm (f (Cx x))) b)) [269]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "&0 <= x /\\ abs x < &1 <=> &0 <= x /\\ x < &1")]),6,5,4,3,9,8,67,69,81,172,268;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         real_le (real_of_num 0) (Re (Cx x))
                         ==> real_lt (vector_norm (Cx x))
                             (real_of_num 1)
                         ==> real_le (vector_norm (f (Cx x))) b)) [270]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [COMPLEX_NORM_CX; RE_CX; IMP_IMP]),6,5,4,3,9,8,67,69,81,172,269;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         real x /\
                         real_le (real_of_num 0) (Re x) /\
                         real_lt (vector_norm x) (real_of_num 1)
                         ==> real_le (vector_norm (f x)) b)) [271]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [IMP_CONJ; FORALL_REAL]),6,5,4,3,9,8,67,69,81,172,270;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         x IN
                         IMAGE f
                         {t | real t /\
                              real_le (real_of_num 0) (Re t) /\
                              real_lt (vector_norm t) (real_of_num 1)}
                         ==> real_le (vector_norm x) b)) [272]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [FORALL_IN_IMAGE; IN_ELIM_THM]),6,5,4,3,9,8,67,69,81,172,271;
              ~(?b.
                    real_lt (real_of_num 0) b /\
                    (!x.
                         x IN
                         {f t | real t /\
                                real_le (real_of_num 0) (Re t) /\
                                real_lt (vector_norm t) (real_of_num 1)}
                         ==> real_le (vector_norm x) b)) [273]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),6,5,4,3,9,8,67,69,81,172,272;
              ~bounded
               {f t | real t /\
                      real_le (real_of_num 0) (Re t) /\
                      real_lt (vector_norm t) (real_of_num 1)} [274]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [BOUNDED_POS]),6,5,4,3,9,8,67,69,81,172,273;
              !B.
                  real_lt (real_of_num 0) B /\
                  (!m n. real_le (vector_norm (vsum (m..n) c)) B)
                  ==> (?b.
                           real_lt (real_of_num 0) b /\
                           (!x.
                                real x /\
                                real_le (real_of_num 0) (Re x) /\
                                real_lt (vector_norm x) (real_of_num 1)
                                ==> real_le (vector_norm (f x)) b)) [275]
              proof
                let B be real;
                (!m n. real_le (vector_norm (vsum (m..n) c)) B)
                ==> real_lt (real_of_num 0) B
                ==> (?b.
                         real_lt (real_of_num 0) b /\
                         (!x.
                              real x /\
                              real_le (real_of_num 0) (Re x) /\
                              real_lt (vector_norm x) (real_of_num 1)
                              ==> real_le (vector_norm (f x)) b)) [276]
                proof
                  assume !m n. real_le (vector_norm (vsum (m..n) c)) B [277];
                  assume real_lt (real_of_num 0) B [278];
                  !z.
                      real z /\
                      real_le (real_of_num 0) (Re z) /\
                      real_lt (vector_norm z) (real_of_num 1)
                      ==> real_le (vector_norm (f z))
                          (real_mul (real_of_num 2) B) [279]
                  proof
                    let z be real^2;
                    real_lt (vector_norm z) (real_of_num 1)
                    ==> real_le (real_of_num 0) (Re z)
                    ==> real z
                    ==> real_le (vector_norm (f z))
                        (real_mul (real_of_num 2) B) [280]
                    proof
                      assume real_lt (vector_norm z) (real_of_num 1) [281];
                      assume real_le (real_of_num 0) (Re z) [282];
                      assume real z [283];
                      !n.
                          (\x.
                               real_le
                               (vector_norm
                               (vsum (1..x)
                               (\k. complex_mul (c k) (b z k))))
                               (real_mul (real_of_num 2) B))
                          n [284]
                      proof
                        let n be num;
                        !t.
                            real_lt (vector_norm (Cx t))
                            (real_of_num 1)
                            ==> real_le (real_of_num 0) (Re (Cx t))
                            ==> (!n.
                                     1 <= n
                                     ==> real (b (Cx t) n) /\
                                         real_le (real_of_num 0)
                                         (Re (b (Cx t) n))) /\
                                (!n.
                                     1 <= n
                                     ==> real_le
                                         (Re (b (Cx t) (n + 1)))
                                         (Re (b (Cx t) n))) [285]
                        proof
                          let t be real;
                          assume real_lt (vector_norm (Cx t))
                                 (real_of_num 1) [286];
                          assume real_le (real_of_num 0) (Re (Cx t)) [287];
                          real_lt (real_abs t) (real_of_num 1)
                          ==> real_le (real_of_num 0) t
                          ==> (!n.
                                   1 <= n
                                   ==> real (b (Cx t) n) /\
                                       real_le (real_of_num 0)
                                       (Re (b (Cx t) n))) /\
                              (!n.
                                   1 <= n
                                   ==> real_le (Re (b (Cx t) (n + 1)))
                                       (Re (b (Cx t) n))) [288]
                          proof
                            assume real_lt (real_abs t) (real_of_num 1) [289];
                            assume real_le (real_of_num 0) t [290];
                            !n.
                                real_lt (real_of_num 0)
                                (sum (0..n) (\m. real_pow t m)) [291]
                            proof
                              let n be num;
                              real_le (real_of_num 0)
                              (sum (0 + 1..n) (\m. real_pow t m)) [292]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] (ASM_SIMP_TAC [SUM_POS_LE_NUMSEG; REAL_POW_LE]),6,5,4,3,9,8,67,69,81,172,278,277,290,289;
                              real_lt (real_of_num 0)
                              (real_add (real_of_num 1)
                              (sum (0 + 1..n) (\m. real_pow t m))) [293]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x ==> &0 < &1 + x"))),6,5,4,3,9,8,67,69,81,172,278,277,290,289,292;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] 1 (SIMP_TAC [LE_0; SUM_CLAUSES_LEFT; real_pow]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,293;
                            (!n.
                                 real_lt (real_of_num 0)
                                 (sum (0..n) (\m. real_pow t m)))
                            ==> (!n.
                                     1 <= n
                                     ==> real (b (Cx t) n) /\
                                         real_le (real_of_num 0)
                                         (Re (b (Cx t) n))) /\
                                (!n.
                                     1 <= n
                                     ==> real_le
                                         (Re (b (Cx t) (n + 1)))
                                         (Re (b (Cx t) n))) [294]
                            proof
                              assume !n.
                                         real_lt (real_of_num 0)
                                         (sum (0..n)
                                         (\m. real_pow t m)) [295];
                              !n.
                                  1 <= n
                                  ==> real (b (Cx t) n) /\
                                      real_le (real_of_num 0)
                                      (Re (b (Cx t) n)) [296]
                              proof
                                let n be num;
                                1 <= n
                                ==> real (b (Cx t) n) /\
                                    real_le (real_of_num 0)
                                    (Re (b (Cx t) n)) [297]
                                proof
                                  assume 1 <= n [298];
                                  real_le
                                  (real_mul (real_of_num n)
                                  (real_pow t n))
                                  (sum (0..n - 1) (\m. real_pow t n)) [299] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [SUM_CONST_NUMSEG;
  ARITH_RULE (parse_term "1 <= n ==> n - 1 + 1 = n");
  SUB_0;
  REAL_LE_REFL]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298;
                                  !i.
                                      0 <= i /\ i <= n - 1
                                      ==> real_le
                                          ((\m. real_pow t n) i)
                                          ((\i. real_pow t i) i) [300]
                                  proof
                                    let i be num;
                                    i <= n - 1
                                    ==> 0 <= i
                                    ==> real_le ((\m. real_pow t n) i)
                                        ((\i. real_pow t i) i) [301]
                                    proof
                                      assume i <= n - 1 [302];
                                      assume 0 <= i [303];
                                      real_le t (real_of_num 1) [304]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] (TRY ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,303,302;
                                      i <= n [305]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,303,302;
                                      real_le (real_of_num 0) t /\
                                      real_le t (real_of_num 1) /\
                                      i <= n [306]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,303,302,290,304,305;
                                      real_le (real_pow t n)
                                      (real_pow t i) [307]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO_INV),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,303,302,306;
                                    qed
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,303,302,307;
                                  qed
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,301;
                                  real_le
                                  (sum (0..n - 1) (\m. real_pow t n))
                                  (sum (0..n - 1) (\i. real_pow t i)) [308]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,300;
                                  real_le
                                  (sum (0..n - 1) (\m. real_pow t n))
                                  (real_mul (real_of_num 1)
                                  (sum (0..n - 1) (\i. real_pow t i))) [309]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,308;
                                  real_le
                                  (real_mul (real_of_num n)
                                  (real_pow t n))
                                  (sum (0..n - 1) (\m. real_pow t n)) /\
                                  real_le
                                  (sum (0..n - 1) (\m. real_pow t n))
                                  (real_mul (real_of_num 1)
                                  (sum (0..n - 1) (\i. real_pow t i))) [310]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,299,309;
                                  ?y.
                                      real_le
                                      (real_mul (real_of_num n)
                                      (real_pow t n))
                                      y /\
                                      real_le y
                                      (real_mul (real_of_num 1)
                                      (sum (0..n - 1)
                                      (\i. real_pow t i))) [311]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(0..n-1) (\\m. t pow n)")),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,310;
                                  real_le
                                  (real_mul (real_of_num n)
                                  (real_pow t n))
                                  (real_mul (real_of_num 1)
                                  (sum (0..n - 1) (\i. real_pow t i))) [312]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,311;
                                  real_le
                                  (real_div
                                   (real_mul (real_of_num n)
                                   (real_pow t n))
                                  (sum (0..n - 1) (\i. real_pow t i)))
                                  (real_of_num 1) [313]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,312;
                                  real_le
                                  (real_mul
                                   (real_div (real_pow t n)
                                   (sum (0..n - 1) (\i. real_pow t i)))
                                  (real_of_num n))
                                  (real_of_num 1) [314]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x / y * &n = (&n * x) / y")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,313;
                                  real_le
                                  (real_mul (real_pow t n)
                                  (real_inv
                                  (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul (real_of_num 1)
                                  (real_inv (real_of_num n))) [315]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,314;
                                  real_le
                                  (real_mul (real_pow t n)
                                  (real_inv
                                  (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_inv (real_of_num n)) [316]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,315;
                                  real_le
                                  (real_mul
                                   (real_mul (real_pow t n)
                                   (real_div
                                    (real_inv
                                    (real_sub (real_of_num 1) t))
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_sub (real_of_num 1) t))
                                  (real_inv (real_of_num n)) [317]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [real_div;
  REAL_FIELD
    (parse_term "abs(t) < &1 ==> (x * inv(&1 - t) * y) * (&1 - t) = x * y")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,316;
                                  real_le
                                  (real_mul (real_pow t n)
                                  (real_mul
                                   (real_inv
                                   (real_sub (real_of_num 1) t))
                                  (real_inv
                                  (sum (0..n - 1) (\i. real_pow t i)))))
                                  (real_mul (real_inv (real_of_num n))
                                  (real_inv
                                  (real_sub (real_of_num 1) t))) [318]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM real_div;
  REAL_LE_RDIV_EQ;
  REAL_LT_MUL;
  REAL_OF_NUM_LT;
  LE_1;
  REAL_ARITH (parse_term "abs t < &1 ==> &0 < &1 - t")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,317;
                                  real_le
                                  (real_div (real_pow t n)
                                  (real_mul
                                   (real_sub (real_of_num 1) t)
                                  (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_inv
                                  (real_mul (real_of_num n)
                                  (real_sub (real_of_num 1) t))) [319]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_div; REAL_INV_MUL]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,318;
                                  real_le (real_of_num 0)
                                  (real_sub
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_sub (real_of_num 1) t)))
                                  (real_div (real_pow t n)
                                  (real_sub (real_of_num 1)
                                  (real_pow t n)))) [320]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_SUB_POW_L1; REAL_SUB_LE]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,319;
                                  real
                                  (vector_sub
                                   (complex_inv
                                   (complex_mul (Cx (real_of_num n))
                                   (vector_sub (Cx (real_of_num 1))
                                   (Cx t))))
                                  (complex_div (complex_pow (Cx t) n)
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow (Cx t) n)))) /\
                                  real_le (real_of_num 0)
                                  (Re
                                  (vector_sub
                                   (complex_inv
                                   (complex_mul (Cx (real_of_num n))
                                   (vector_sub (Cx (real_of_num 1))
                                   (Cx t))))
                                  (complex_div (complex_pow (Cx t) n)
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow (Cx t) n))))) [321] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM CX_SUB;
  GSYM CX_POW;
  GSYM CX_DIV;
  GSYM CX_MUL;
  GSYM CX_INV;
  REAL_CX;
  RE_CX]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,320;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,298,321;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,297;
                              !n.
                                  1 <= n
                                  ==> real_le (Re (b (Cx t) (n + 1)))
                                      (Re (b (Cx t) n)) [322]
                              proof
                                let n be num;
                                1 <= n
                                ==> real_le (Re (b (Cx t) (n + 1)))
                                    (Re (b (Cx t) n)) [323]
                                proof
                                  assume 1 <= n [324];
                                  real_le (real_of_num 0)
                                  (real_sub (real_of_num 1) t) [325]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  (real_sub:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_pow:real->num->real) (t:real)
                                   (n:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (1..(n:num))
                                  (\(x:num).
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        (t:real)
                                       (n:num))
                                       ((real_pow:real->num->real)
                                        (t:real)
                                       (x:num)))))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (1..(n:num))
                                  (\(_3678021:num).
                                       (real_mul:real->real->real)
                                       ((real_pow:real->num->real)
                                        (t:real)
                                       (n:num))
                                       ((real_pow:real->num->real)
                                        (t:real)
                                       (_3678021:num)))) =
                                  (real_pow:real->num->real) (t:real)
                                  (n:num) [326]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ARITH (parse_term "(x + y) - y:real = x")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  (real_sub:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_pow:real->num->real) (t:real)
                                   (n:num))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (1..(n:num))
                                  (\(x:num).
                                       (real_pow:real->num->real)
                                       (t:real)
                                       ((n:num) + (x:num)))))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (1..(n:num) - 1 + 1)
                                  (\(_3678021:num).
                                       (real_pow:real->num->real)
                                       (t:real)
                                       ((n:num) + (_3678021:num)))) =
                                  (real_pow:real->num->real) (t:real)
                                  (n:num) [327]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; REAL_POW_ADD]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,326;
                                  (real_sub:real->real->real)
                                  ((sum:(num->bool)->(num->real)->real)
                                   (0..(n:num))
                                  (\(x:num).
                                       (real_pow:real->num->real)
                                       (t:real)
                                       ((n:num) + (x:num))))
                                  ((sum:(num->bool)->(num->real)->real)
                                   (1..(n:num) - 1 + 1)
                                  (\(_3678021:num).
                                       (real_pow:real->num->real)
                                       (t:real)
                                       ((n:num) + (_3678021:num)))) =
                                  (real_pow:real->num->real) (t:real)
                                  (n:num) [328]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUM_CLAUSES_LEFT; LE_0; GSYM SUM_LMUL; ADD_CLAUSES]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,327;
                                  real_sub
                                  (sum (0..n) (\x. real_pow t (n + x)))
                                  (sum (0..n - 1)
                                  (\x. real_pow t (n + x + 1))) =
                                  real_pow t n [329]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (SPEC (parse_term "1") SUM_OFFSET); SUB_ADD; ADD_CLAUSES]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,328;
                                  real_sub
                                  (sum (0..n) (\x. real_pow t (n + x)))
                                  (sum (0..n - 1)
                                  (\x. real_pow t ((n + 1) + x))) =
                                  real_pow t n [330]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "(n + 1) + x = n + x + 1")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,329;
                                  real_sub
                                  (real_mul (real_pow t n)
                                  (sum (0..n) (\m. real_pow t m)))
                                  (real_mul (real_pow t (n + 1))
                                  (sum (0..n - 1) (\m. real_pow t m))) =
                                  real_pow t n [331]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_LMUL; GSYM REAL_POW_ADD]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,330;
                                  real_le (real_of_num 0)
                                  (real_of_num n) [332]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_le (real_of_num 0)
                                  (real_add (real_of_num n)
                                  (real_of_num 1)) [333]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_le (real_of_num 0)
                                  (sum (0..n - 1) (\i. real_pow t i)) [334]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_LE; SUM_POS_LE_NUMSEG]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_le (real_of_num 0)
                                  (sum (0..n) (\i. real_pow t i)) [335]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_LE; SUM_POS_LE_NUMSEG]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_le (real_of_num 0)
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i)))) [336]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 4 (REPEAT
  (then_ (then_ (MATCH_MP_TAC REAL_LE_MUL) CONJ_TAC)
     (REWRITE_TAC [REAL_LE_INV_EQ]))),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,332,333,334,335;
                                  real_mul
                                  (real_mul
                                   (real_mul
                                    (sum (0..n - 1) (\k. real_pow t k))
                                   (sum (0..n - 1) (\k. real_pow t k)))
                                  (real_mul (real_inv (real_of_num n))
                                  (real_inv (real_of_num n))))
                                  (real_mul
                                   (real_mul
                                    (sum (0..n) (\k. real_pow t k))
                                   (sum (0..n) (\k. real_pow t k)))
                                  (real_mul
                                   (real_inv
                                   (real_add (real_of_num n)
                                   (real_of_num 1)))
                                  (real_inv
                                  (real_add (real_of_num n)
                                  (real_of_num 1))))) =
                                  real_mul
                                  (real_mul
                                   (real_mul (real_inv (real_of_num n))
                                   (real_inv
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul (real_inv (real_of_num n))
                                  (real_inv
                                  (real_add (real_of_num n)
                                  (real_of_num 1)))))
                                  (real_mul
                                   (real_mul
                                    (sum (0..n - 1) (\i. real_pow t i))
                                   (sum (0..n - 1) (\i. real_pow t i)))
                                  (real_mul
                                   (sum (0..n) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i)))) [337]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_AC]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_mul
                                  (real_div
                                   (real_pow
                                    (sum (0..n - 1) (\k. real_pow t k))
                                   2)
                                  (real_pow (real_of_num n) 2))
                                  (real_div
                                   (real_pow
                                    (sum (0..n) (\k. real_pow t k))
                                   2)
                                  (real_pow
                                   (real_add (real_of_num n)
                                   (real_of_num 1))
                                  2)) =
                                  real_pow
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i))))
                                  2 [338]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_2; real_div; REAL_INV_MUL; REAL_POW_MUL]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,337;
                                  real_le t (real_of_num 1) [339]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  n - 1 + n <= n * 2 [340]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324;
                                  real_le t (real_of_num 1) /\
                                  n - 1 + n <= n * 2 [341]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,339,340;
                                  real_le (real_of_num 0) t /\
                                  real_le t (real_of_num 1) /\
                                  n - 1 + n <= n * 2 [342]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,341;
                                  real_le (real_pow t (n * 2))
                                  (real_pow t (n - 1 + n)) [343]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO_INV),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,342;
                                  real_le (real_pow (real_pow t n) 2)
                                  (real_mul (real_pow t (n - 1))
                                  (real_pow t n)) [344]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD; REAL_POW_POW]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,343;
                                  real_mul
                                  (real_div
                                   (real_pow
                                    (sum (0..n - 1) (\k. real_pow t k))
                                   2)
                                  (real_pow (real_of_num n) 2))
                                  (real_div
                                   (real_pow
                                    (sum (0..n) (\k. real_pow t k))
                                   2)
                                  (real_pow
                                   (real_add (real_of_num n)
                                   (real_of_num 1))
                                  2)) =
                                  real_pow
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i))))
                                  2 /\
                                  real_le (real_pow (real_pow t n) 2)
                                  (real_mul (real_pow t (n - 1))
                                  (real_pow t n)) [345]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,338,344;
                                  real_le
                                  (real_mul (real_pow t (n - 1))
                                  (real_pow t n))
                                  (real_mul
                                   (real_div
                                    (real_pow
                                     (sum (0..n - 1)
                                     (\k. real_pow t k))
                                    2)
                                   (real_pow (real_of_num n) 2))
                                  (real_div
                                   (real_pow
                                    (sum (0..n) (\k. real_pow t k))
                                   2)
                                  (real_pow
                                   (real_add (real_of_num n)
                                   (real_of_num 1))
                                  2)))
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [346]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x = y /\\ a <= b ==> b <= x ==> a <= y"))),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,345;
                                  (real_le (real_of_num 0)
                                   (real_pow t (n - 1)) /\
                                   real_le (real_of_num 0)
                                   (real_pow t n)
                                   ==> real_le
                                       (real_mul (real_pow t (n - 1))
                                       (real_pow t n))
                                       (real_mul
                                        (real_div
                                         (real_pow
                                          (sum (0..n - 1)
                                          (\k. real_pow t k))
                                         2)
                                        (real_pow (real_of_num n) 2))
                                       (real_div
                                        (real_pow
                                         (sum (0..n)
                                         (\k. real_pow t k))
                                        2)
                                       (real_pow
                                        (real_add (real_of_num n)
                                        (real_of_num 1))
                                       2))))
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [347]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_POW_LE; REAL_LE_MUL; REAL_ARITH (parse_term "&0 <= &n + &1")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,346;
                                  real_le (real_pow t (n - 1))
                                  (real_div
                                   (real_pow
                                    (sum (0..n - 1) (\k. real_pow t k))
                                   2)
                                  (real_pow (real_of_num n) 2)) /\
                                  real_le (real_pow t n)
                                  (real_div
                                   (real_pow
                                    (sum (0..n) (\k. real_pow t k))
                                   2)
                                  (real_pow
                                   (real_add (real_of_num n)
                                   (real_of_num 1))
                                  2))
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [348]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REWRITE_RULE
           [TAUT
              (parse_term
                 "a /\\ b /\\ c /\\ d ==> e <=> b /\\ d ==> a /\\ c ==> e")]
           REAL_LE_MUL2)))),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,347;
                                  real_le
                                  (real_mul (real_pow t (n - 1))
                                  (real_pow (real_of_num n) 2))
                                  (real_pow
                                   (sum (0..n - 1) (\k. real_pow t k))
                                  2) /\
                                  real_le
                                  (real_mul (real_pow t n)
                                  (real_pow
                                   (real_add (real_of_num n)
                                   (real_of_num 1))
                                  2))
                                  (real_pow
                                   (sum (0..n) (\k. real_pow t k))
                                  2)
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [349]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_LE_RDIV_EQ;
  REAL_POW_LT;
  REAL_OF_NUM_LT;
  LE_1;
  REAL_ARITH (parse_term "&0 < &n + &1")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,348;
                                  real_le
                                  (real_mul
                                   (real_pow (real_of_num n) 2)
                                  (real_pow t (n - 1)))
                                  (real_pow
                                   (sum (0..n - 1) (\k. real_pow t k))
                                  2) /\
                                  real_le
                                  (real_mul
                                   (real_pow
                                    (real_add (real_of_num n)
                                    (real_of_num 1))
                                   2)
                                  (real_pow t n))
                                  (real_pow
                                   (sum (0..n) (\k. real_pow t k))
                                  2)
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [350]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,349;
                                  real_le
                                  (real_mul
                                   (real_pow (real_of_num n) 2)
                                  (real_pow t (n - 1)))
                                  (real_pow
                                   (sum (0..n - 1) (\k. real_pow t k))
                                  2)
                                  ==> real_le
                                      (real_mul
                                       (real_pow
                                        (real_add (real_of_num n)
                                        (real_of_num 1))
                                       2)
                                      (real_pow t n))
                                      (real_pow
                                       (sum (0..n) (\k. real_pow t k))
                                      2)
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [351]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,350;
                                  (real_le (real_of_num 0) t
                                   ==> real_le
                                       (real_mul
                                        (real_pow
                                         (real_add
                                          (real_of_num (n - 1))
                                         (real_of_num 1))
                                        2)
                                       (real_pow t (n - 1)))
                                       (real_pow
                                        (sum (0..n - 1)
                                        (\k. real_pow t k))
                                       2))
                                  ==> (real_le (real_of_num 0) t
                                       ==> real_le
                                           (real_mul
                                            (real_pow
                                             (real_add (real_of_num n)
                                             (real_of_num 1))
                                            2)
                                           (real_pow t n))
                                           (real_pow
                                            (sum (0..n)
                                            (\k. real_pow t k))
                                           2))
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [352]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM REAL_OF_NUM_SUB; REAL_SUB_ADD]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,351;
                                  (real_le (real_of_num 0) t
                                   ==> real_le
                                       (real_mul
                                        (real_pow
                                         (real_add (real_of_num n)
                                         (real_of_num 1))
                                        2)
                                       (real_pow t n))
                                       (real_pow
                                        (sum (0..n) (\k. real_pow t k))
                                       2))
                                  ==> real_le
                                      (real_pow (real_pow t n) 2)
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      2) [353]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n - 1"; parse_term "t:real"] AGM_SPECIAL)),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,352;
                                  real_le (real_pow (real_pow t n) 2)
                                  (real_pow
                                   (real_mul
                                    (real_inv
                                    (real_mul (real_of_num n)
                                    (real_add (real_of_num n)
                                    (real_of_num 1))))
                                   (real_mul
                                    (sum (0..n - 1) (\i. real_pow t i))
                                   (sum (0..n) (\i. real_pow t i))))
                                  2) [354]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "t:real"] AGM_SPECIAL)),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,353;
                                  real_le (real_of_num 0)
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i)))) /\
                                  real_le (real_pow (real_pow t n) 2)
                                  (real_pow
                                   (real_mul
                                    (real_inv
                                    (real_mul (real_of_num n)
                                    (real_add (real_of_num n)
                                    (real_of_num 1))))
                                   (real_mul
                                    (sum (0..n - 1) (\i. real_pow t i))
                                   (sum (0..n) (\i. real_pow t i))))
                                  2) [355]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,336,354;
                                  ~(2 = 0) /\
                                  real_le (real_of_num 0)
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i)))) /\
                                  real_le (real_pow (real_pow t n) 2)
                                  (real_pow
                                   (real_mul
                                    (real_inv
                                    (real_mul (real_of_num n)
                                    (real_add (real_of_num n)
                                    (real_of_num 1))))
                                   (real_mul
                                    (sum (0..n - 1) (\i. real_pow t i))
                                   (sum (0..n) (\i. real_pow t i))))
                                  2) [356]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,355;
                                  ?n'.
                                      ~(n' = 0) /\
                                      real_le (real_of_num 0)
                                      (real_mul
                                       (real_inv
                                       (real_mul (real_of_num n)
                                       (real_add (real_of_num n)
                                       (real_of_num 1))))
                                      (real_mul
                                       (sum (0..n - 1)
                                       (\i. real_pow t i))
                                      (sum (0..n) (\i. real_pow t i)))) /\
                                      real_le
                                      (real_pow (real_pow t n) n')
                                      (real_pow
                                       (real_mul
                                        (real_inv
                                        (real_mul (real_of_num n)
                                        (real_add (real_of_num n)
                                        (real_of_num 1))))
                                       (real_mul
                                        (sum (0..n - 1)
                                        (\i. real_pow t i))
                                       (sum (0..n) (\i. real_pow t i))))
                                      n') [357]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2")),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,356;
                                  real_le (real_pow t n)
                                  (real_mul
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_add (real_of_num n)
                                   (real_of_num 1))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i)))) [358]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE2_REV),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,357;
                                  real_le
                                  (real_div (real_pow t n)
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i))))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1)))) [359]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LDIV_EQ;
  REAL_LT_MUL;
  GSYM REAL_OF_NUM_ADD;
  REAL_OF_NUM_LE;
  REAL_FIELD
    (parse_term "&1 <= n ==> inv(n) - inv(n + &1) = inv(n * (n + &1))")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,358;
                                  real_le
                                  (real_div
                                   (real_sub
                                    (real_mul (real_pow t n)
                                    (sum (0..n) (\i. real_pow t i)))
                                   (real_mul (real_pow t (n + 1))
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul
                                   (sum (0..n - 1) (\i. real_pow t i))
                                  (sum (0..n) (\i. real_pow t i))))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1)))) [360] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "t pow n * sum (0..n) (\\m. t pow m) -\n                t pow (n + 1) * sum (0..n - 1) (\\m. t pow m) = t pow n")
  SUBST1_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,331,359;
                                  real_le
                                  (real_sub
                                   (real_mul (real_pow t n)
                                   (real_inv
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul (real_pow t (n + 1))
                                  (real_inv
                                  (sum (0..n) (\i. real_pow t i)))))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1)))) [361]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM real_div;
  REAL_FIELD
    (parse_term
       "&0 < y /\\ &0 < z ==> x / y - w / z = (x * z - w * y) / (y * z)")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,360;
                                  real_le (real_of_num 0)
                                  (real_sub (real_of_num 1) t) /\
                                  real_le
                                  (real_sub
                                   (real_mul (real_pow t n)
                                   (real_inv
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul (real_pow t (n + 1))
                                  (real_inv
                                  (sum (0..n) (\i. real_pow t i)))))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1)))) [362]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,325,361;
                                  real_le (real_of_num 0)
                                  (real_inv
                                  (real_sub (real_of_num 1) t)) /\
                                  real_le
                                  (real_sub
                                   (real_mul (real_pow t n)
                                   (real_inv
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul (real_pow t (n + 1))
                                  (real_inv
                                  (sum (0..n) (\i. real_pow t i)))))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1)))) [363]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,362;
                                  real_le
                                  (real_mul
                                   (real_inv
                                   (real_sub (real_of_num 1) t))
                                  (real_sub
                                   (real_mul (real_pow t n)
                                   (real_inv
                                   (sum (0..n - 1) (\i. real_pow t i))))
                                  (real_mul (real_pow t (n + 1))
                                  (real_inv
                                  (sum (0..n) (\i. real_pow t i))))))
                                  (real_mul
                                   (real_inv
                                   (real_sub (real_of_num 1) t))
                                  (real_sub (real_inv (real_of_num n))
                                  (real_inv (real_of_num (n + 1))))) [364]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,363;
                                  real_le
                                  (real_sub
                                   (real_mul
                                    (real_inv (real_of_num (n + 1)))
                                   (real_inv
                                   (real_sub (real_of_num 1) t)))
                                  (real_mul (real_pow t (n + 1))
                                  (real_mul
                                   (real_inv
                                   (real_sub (real_of_num 1) t))
                                  (real_inv
                                  (sum (0..n) (\i. real_pow t i))))))
                                  (real_sub
                                   (real_mul (real_inv (real_of_num n))
                                   (real_inv
                                   (real_sub (real_of_num 1) t)))
                                  (real_mul (real_pow t n)
                                  (real_mul
                                   (real_inv
                                   (real_sub (real_of_num 1) t))
                                  (real_inv
                                  (sum (0..n - 1) (\i. real_pow t i)))))) [365]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "x * t - y * t * z <= u * t - v * t * w <=>\n                          t * (v * w - y * z) <= t * (u - x)")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,364;
                                  real_le
                                  (real_sub
                                   (real_inv
                                   (real_mul (real_of_num (n + 1))
                                   (real_sub (real_of_num 1) t)))
                                  (real_div (real_pow t (n + 1))
                                  (real_mul
                                   (real_sub (real_of_num 1) t)
                                  (sum (0..(n + 1) - 1)
                                  (\i. real_pow t i)))))
                                  (real_sub
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_sub (real_of_num 1) t)))
                                  (real_div (real_pow t n)
                                  (real_mul
                                   (real_sub (real_of_num 1) t)
                                  (sum (0..n - 1) (\i. real_pow t i))))) [366]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_SUB; REAL_INV_MUL; real_div]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,365;
                                  real_le
                                  (real_sub
                                   (real_inv
                                   (real_mul (real_of_num (n + 1))
                                   (real_sub (real_of_num 1) t)))
                                  (real_div (real_pow t (n + 1))
                                  (real_sub (real_of_num 1)
                                  (real_pow t (n + 1)))))
                                  (real_sub
                                   (real_inv
                                   (real_mul (real_of_num n)
                                   (real_sub (real_of_num 1) t)))
                                  (real_div (real_pow t n)
                                  (real_sub (real_of_num 1)
                                  (real_pow t n)))) [367]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_SUB_POW_L1; ARITH_RULE (parse_term "1 <= n + 1")]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,366;
                                  real_le
                                  (Re
                                  (vector_sub
                                   (complex_inv
                                   (complex_mul
                                    (Cx (real_of_num (n + 1)))
                                   (vector_sub (Cx (real_of_num 1))
                                   (Cx t))))
                                  (complex_div
                                   (complex_pow (Cx t) (n + 1))
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow (Cx t) (n + 1))))))
                                  (Re
                                  (vector_sub
                                   (complex_inv
                                   (complex_mul (Cx (real_of_num n))
                                   (vector_sub (Cx (real_of_num 1))
                                   (Cx t))))
                                  (complex_div (complex_pow (Cx t) n)
                                  (vector_sub (Cx (real_of_num 1))
                                  (complex_pow (Cx t) n))))) [368] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM CX_SUB;
  GSYM CX_POW;
  GSYM CX_DIV;
  GSYM CX_MUL;
  GSYM CX_INV;
  REAL_CX;
  RE_CX]),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,367;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,324,368;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,323;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,295,296,322;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. &0 < sum(0..n) (\\m. t pow m)") ASSUME_TAC),6,5,4,3,9,8,67,69,81,172,278,277,290,289,291,294;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RE_CX; COMPLEX_NORM_CX])),6,5,4,3,9,8,67,69,81,172,278,277,287,286,288;
                        (!n.
                             1 <= n
                             ==> real (b z n) /\
                                 real_le (real_of_num 0) (Re (b z n))) /\
                        (!n.
                             1 <= n
                             ==> real_le (Re (b z (n + 1)))
                                 (Re (b z n))) [369]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "t:real") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [REAL_EXISTS]))),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,285;
                        real_lt (vector_norm (Cx (real_of_num 1)))
                        (real_of_num 1)
                        ==> real_le (real_of_num 0)
                            (Re (Cx (real_of_num 1)))
                        ==> real (Cx (real_of_num 1))
                        ==> F [370]
                        proof
                          assume real_lt
                                 (vector_norm (Cx (real_of_num 1)))
                                 (real_of_num 1) [371];
                          assume real_le (real_of_num 0)
                                 (Re (Cx (real_of_num 1))) [372];
                          assume real (Cx (real_of_num 1)) [373];
                          real_lt (vector_norm (Cx (real_of_num 1)))
                          (real_of_num 1)
                          ==> F [374]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""] (REWRITE_TAC [COMPLEX_NORM_CX; REAL_LT_REFL; REAL_ABS_NUM]),6,5,4,3,9,8,67,69,81,172,278,277,373,372;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "norm(Cx(&1)) < &1")),6,5,4,3,9,8,67,69,81,172,278,277,373,372,371,374;
                        ~(Cx (real_of_num 1) = z) [375]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,370;
                        ~(vector_sub (Cx (real_of_num 1)) z =
                          Cx (real_of_num 0)) [376]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_SUB_0]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,375;
                        complex_mul (vector_sub (Cx (real_of_num 1)) z)
                        (complex_inv
                        (vector_sub (Cx (real_of_num 1)) z)) =
                        Cx (real_of_num 1) [377]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPLEX_MUL_RINV),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,376;
                        vector_sub
                        (complex_mul (complex_inv (Cx (real_of_num 1)))
                        (complex_inv
                        (vector_sub (Cx (real_of_num 1)) z)))
                        (complex_mul z
                        (complex_inv
                        (vector_sub (Cx (real_of_num 1)) z))) =
                        Cx (real_of_num 1) [378]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_INV_1]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,377;
                        vector_sub
                        (complex_inv
                        (complex_mul (Cx (real_of_num 1))
                        (vector_sub (Cx (real_of_num 1)) z)))
                        (complex_div (complex_pow z 1)
                        (vector_sub (Cx (real_of_num 1))
                        (complex_pow z 1))) =
                        Cx (real_of_num 1) [379]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_POW_1; COMPLEX_INV_MUL; complex_div]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,378;
                        b z 1 = Cx (real_of_num 1) [380]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "b"),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,379;
                        1 <= 1 [381]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] (REWRITE_TAC [LE_REFL]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281;
                        (!n.
                             1 <= 1
                             ==> real_le
                                 (vector_norm
                                 (vsum (1..n)
                                 (\k. complex_mul (c k) (b z k))))
                                 (real_mul (real_of_num 2) B))
                        ==> real_le
                            (vector_norm
                            (vsum (1..n)
                            (\k. complex_mul (c k) (b z k))))
                            (real_mul (real_of_num 2) B) [382]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,381;
                        (!n.
                             1 <= 1
                             ==> real_le
                                 (vector_norm
                                 (vsum (1..n)
                                 (\k. complex_mul (c k) (b z k))))
                                 (real_mul (real_of_num 2)
                                 (real_mul B
                                 (vector_norm (Cx (real_of_num 1))))))
                        ==> real_le
                            (vector_norm
                            (vsum (1..n)
                            (\k. complex_mul (c k) (b z k))))
                            (real_mul (real_of_num 2) B) [383]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_NUM; REAL_MUL_RID]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,382;
                        (!n.
                             1 <= 1
                             ==> real_le
                                 (vector_norm
                                 (vsum (1..n)
                                 (\k. complex_mul (c k) (b z k))))
                                 (real_mul (real_of_num 2)
                                 (real_mul B (vector_norm (b z 1)))))
                        ==> real_le
                            (vector_norm
                            (vsum (1..n)
                            (\k. complex_mul (c k) (b z k))))
                            (real_mul (real_of_num 2) B) [384]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(b:complex->num->complex) z 1 = Cx(&1)") SUBST1_TAC),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,380,383;
                        (!m n.
                             1 <= m
                             ==> real_le
                                 (vector_norm
                                 (vsum (m..n)
                                 (\k. complex_mul (c k) (b z k))))
                                 (real_mul (real_of_num 2)
                                 (real_mul B (vector_norm (b z m)))))
                        ==> real_le
                            (vector_norm
                            (vsum (1..n)
                            (\k. complex_mul (c k) (b z k))))
                            (real_mul (real_of_num 2) B) [385]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,384;
                        ((!n.
                              1 <= n
                              ==> real (b z n) /\
                                  real_le (real_of_num 0) (Re (b z n))) /\
                         (!n.
                              1 <= n
                              ==> real_le (Re (b z (n + 1)))
                                  (Re (b z n)))
                         ==> (!m n.
                                  1 <= m
                                  ==> real_le
                                      (vector_norm
                                      (vsum (m..n)
                                      (\k. complex_mul (c k) (b z k))))
                                      (real_mul (real_of_num 2)
                                      (real_mul B
                                      (vector_norm (b z m))))))
                        ==> real_le
                            (vector_norm
                            (vsum (1..n)
                            (\k. complex_mul (c k) (b z k))))
                            (real_mul (real_of_num 2) B) [386]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,369,385;
                        (real_lt (real_of_num 0) B /\
                         1 <= 1 /\
                         (!m n.
                              1 <= m
                              ==> real_le (vector_norm (vsum (m..n) c))
                                  B) /\
                         (!n.
                              1 <= n
                              ==> real (b z n) /\
                                  real_le (real_of_num 0) (Re (b z n))) /\
                         (!n.
                              1 <= n
                              ==> real_le (Re (b z (n + 1)))
                                  (Re (b z n)))
                         ==> (!m n.
                                  1 <= m
                                  ==> real_le
                                      (vector_norm
                                      (vsum (m..n)
                                      (\k. complex_mul (c k) (b z k))))
                                      (real_mul (real_of_num 2)
                                      (real_mul B
                                      (vector_norm (b z m))))))
                        ==> (\x.
                                 real_le
                                 (vector_norm
                                 (vsum (1..x)
                                 (\k. complex_mul (c k) (b z k))))
                                 (real_mul (real_of_num 2) B))
                            n [387]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL])),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,386;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "c:num->complex";
     parse_term "(b:complex->num->complex) z";
     parse_term "B:real";
     parse_term "1"] SERIES_DIRICHLET_COMPLEX_VERY_EXPLICIT))),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,387;
                      !x.
                          (\x.
                               real_le
                               (vector_norm
                               (vsum (1..x)
                               (\k. complex_mul (c k) (b z k))))
                               (real_mul (real_of_num 2) B))
                          x [388]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num"))),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,284;
                      eventually
                      (\x.
                           real_le
                           (vector_norm
                           (vsum (1..x)
                           (\k. complex_mul (c k) (b z k))))
                           (real_mul (real_of_num 2) B))
                      sequentially [389]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,388;
                      (eventually:(num->bool)->(num)net->bool)
                      (\(x:num).
                           (real_le:real->real->bool)
                           ((vector_norm:real^2->real)
                           ((vsum:(num->bool)->(num->real^2)->real^2)
                            ((from:num->num->bool) 1 INTER
                             (0..(x:num)))
                           (\(k:num).
                                (complex_mul:real^2->real^2->real^2)
                                ((c:num->real^2) (k:num))
                                ((b:real^2->num->real^2) (z:real^2)
                                (k:num)))))
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real) 2)
                           (B:real)))
                      (sequentially:(num)net) [390]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FROM_INTER_NUMSEG]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,389;
                      ~(trivial_limit:(num)net->bool)
                       (sequentially:(num)net) /\
                      ((\(n:num).
                            (vsum:(num->bool)->(num->real^2)->real^2)
                            ((from:num->num->bool) 1 INTER
                             (0..(n:num)))
                            (\(k:num).
                                 (complex_mul:real^2->real^2->real^2)
                                 ((c:num->real^2) (k:num))
                                 ((b:real^2->num->real^2) (z:real^2)
                                 (k:num)))) -->
                       (vector_neg:real^2->real^2)
                       ((f:real^2->real^2) (z:real^2)))
                      (sequentially:(num)net) /\
                      (eventually:(num->bool)->(num)net->bool)
                      (\(x:num).
                           (real_le:real->real->bool)
                           ((vector_norm:real^2->real)
                           ((\(n:num).
                                 (vsum:(num->bool)->(num->real^2)->real^2)
                                 ((from:num->num->bool) 1 INTER
                                  (0..(n:num)))
                                 (\(k:num).
                                      (complex_mul:real^2->real^2->real^2)
                                      ((c:num->real^2) (k:num))
                                      ((b:real^2->num->real^2)
                                       (z:real^2)
                                      (k:num))))
                           (x:num)))
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real) 2)
                           (B:real)))
                      (sequentially:(num)net) [391]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY; GSYM sums])),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,390;
                      ?f'.
                          ~trivial_limit sequentially /\
                          (f' --> vector_neg (f z)) sequentially /\
                          eventually
                          (\x.
                               real_le (vector_norm (f' x))
                               (real_mul (real_of_num 2) B))
                          sequentially [392]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\n. vsum(from 1 INTER (0..n)) (\\k. c k * b (z:complex) k :complex)")),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,391;
                      real_le (vector_norm (vector_neg (f z)))
                      (real_mul (real_of_num 2) B) [393]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") LIM_NORM_UBOUND)),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,392;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NORM_NEG]),6,5,4,3,9,8,67,69,81,172,278,277,283,282,281,393;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""] 1 (STRIP_TAC),6,5,4,3,9,8,67,69,81,172,278,277,280;
                  !x.
                      real x /\
                      real_le (real_of_num 0) (Re x) /\
                      real_lt (vector_norm x) (real_of_num 1)
                      ==> real_le (vector_norm (f x))
                          (real_mul (real_of_num 2) B) [394]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),6,5,4,3,9,8,67,69,81,172,278,277,279;
                  real_lt (real_of_num 0) (real_mul (real_of_num 2) B) /\
                  (!x.
                       real x /\
                       real_le (real_of_num 0) (Re x) /\
                       real_lt (vector_norm x) (real_of_num 1)
                       ==> real_le (vector_norm (f x))
                           (real_mul (real_of_num 2) B)) [395]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_MUL; REAL_OF_NUM_LT; ARITH]),6,5,4,3,9,8,67,69,81,172,278,277,394;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"; ""; ""] 1 (EXISTS_TAC (parse_term "&2 * B")),6,5,4,3,9,8,67,69,81,172,278,277,395;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (STRIP_TAC),6,5,4,3,9,8,67,69,81,172,276;
              !b.
                  real_lt (real_of_num 0) b /\
                  (!m n. real_le (vector_norm (vsum (m..n) c)) b)
                  ==> (?b.
                           real_lt (real_of_num 0) b /\
                           (!x.
                                real x /\
                                real_le (real_of_num 0) (Re x) /\
                                real_lt (vector_norm x) (real_of_num 1)
                                ==> real_le (vector_norm (f x)) b)) [396]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (X_GEN_TAC (parse_term "B:real")),6,5,4,3,9,8,67,69,81,172,275;
              !b.
                  real_lt (real_of_num 0) b /\
                  (!x m n.
                       x = vsum (m..n) c
                       ==> real_le (vector_norm (vsum (m..n) c)) b)
                  ==> (?b.
                           real_lt (real_of_num 0) b /\
                           (!x.
                                real x /\
                                real_le (real_of_num 0) (Re x) /\
                                real_lt (vector_norm x) (real_of_num 1)
                                ==> real_le (vector_norm (f x)) b)) [397]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC
  [MESON [] (parse_term "(!x a b. x = f a b ==> p a b) <=> (!a b. p a b)")]),6,5,4,3,9,8,67,69,81,172,396;
              (?b.
                   real_lt (real_of_num 0) b /\
                   (!x.
                        x IN
                        {vsum (m..n) c | m IN (:num) /\ n IN (:num)}
                        ==> real_le (vector_norm x) b))
              ==> (?b.
                       real_lt (real_of_num 0) b /\
                       (!x.
                            x IN
                            {t | real t /\
                                 real_le (real_of_num 0) (Re t) /\
                                 real_lt (vector_norm t)
                                 (real_of_num 1)}
                            ==> real_le (vector_norm (f x)) b)) [398]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (SIMP_TAC [IN_ELIM_THM; IN_UNIV; LEFT_IMP_EXISTS_THM]),6,5,4,3,9,8,67,69,81,172,397;
              (?b.
                   real_lt (real_of_num 0) b /\
                   (!x.
                        x IN
                        {vsum (m..n) c | m IN (:num) /\ n IN (:num)}
                        ==> real_le (vector_norm x) b))
              ==> (?b.
                       real_lt (real_of_num 0) b /\
                       (!x.
                            x IN
                            IMAGE f
                            {t | real t /\
                                 real_le (real_of_num 0) (Re t) /\
                                 real_lt (vector_norm t)
                                 (real_of_num 1)}
                            ==> real_le (vector_norm x) b)) [399]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),6,5,4,3,9,8,67,69,81,172,398;
              (?b.
                   real_lt (real_of_num 0) b /\
                   (!x.
                        x IN
                        {vsum (m..n) c | m IN (:num) /\ n IN (:num)}
                        ==> real_le (vector_norm x) b))
              ==> (?b.
                       real_lt (real_of_num 0) b /\
                       (!x.
                            x IN
                            {f t | real t /\
                                   real_le (real_of_num 0) (Re t) /\
                                   real_lt (vector_norm t)
                                   (real_of_num 1)}
                            ==> real_le (vector_norm x) b)) [400]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),6,5,4,3,9,8,67,69,81,172,399;
              bounded {vsum (m..n) c | m IN (:num) /\ n IN (:num)}
              ==> bounded
                  {f t | real t /\
                         real_le (real_of_num 0) (Re t) /\
                         real_lt (vector_norm t) (real_of_num 1)} [401]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (REWRITE_TAC [BOUNDED_POS]),6,5,4,3,9,8,67,69,81,172,400;
              bounded {vsum (1..n) c | n IN (:num)}
              ==> bounded
                  {f t | real t /\
                         real_le (real_of_num 0) (Re t) /\
                         real_lt (vector_norm t) (real_of_num 1)} [402]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP BOUNDED_PARTIAL_SUMS))),6,5,4,3,9,8,67,69,81,172,401;
              (dirichlet_character d c /\ ~(c = chi_0 d)
               ==> bounded {vsum (1..n) c | n IN (:num)})
              ==> ~bounded
                   {f t | real t /\
                          real_le (real_of_num 0) (Re t) /\
                          real_lt (vector_norm t) (real_of_num 1)}
              ==> F [403]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,67,69,81,172,402;
              ~bounded
               {f t | real t /\
                      real_le (real_of_num 0) (Re t) /\
                      real_lt (vector_norm t) (real_of_num 1)}
              ==> F [404] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 1 (MP_TAC
  (SPECL [parse_term "d:num"; parse_term "c:num->complex"]
     BOUNDED_LFUNCTION_PARTIAL_SUMS)),6,5,4,3,9,8,67,69,81,172,403;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"; "+"] 2 (SUBGOAL_THEN
  (parse_term
     "~(bounded\n       { (f:complex->complex)(t) | real t /\\ &0 <= Re t /\\ norm(t) < &1 })")
  MP_TAC),6,5,4,3,9,8,67,69,81,172,274,404;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""; "*"] 2 (SUBGOAL_THEN
  (parse_term
     "!z. norm(z) < &1\n                    ==> ((\\n. vsum {d | d divides n} (\\d. c d) * z pow n) sums\n                         f(z)) (from 1)")
  (LABEL_TAC "+")),6,5,4,3,9,8,67,69,81,82,171;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!z:complex. norm(z) < &1 ==> ((\\n. c(n) * b z n) sums --(f z)) (from 1)")
  (LABEL_TAC "*")),6,5,4,3,9,8,67,69,70,80;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "+"] 1 (ABBREV_TAC
  (parse_term
     "b = \\z n. inv(Cx(&n) * (Cx(&1) - z)) -\n                        z pow n / (Cx(&1) - z pow n)")),6,5,4,3,9,8,67,68;
      ~(?(l:real^2->real^2).
            !(z:real^2).
                (real_lt:real->real->bool)
                ((vector_norm:real^2->real) (z:real^2))
                ((real_of_num:num->real) 1)
                ==> ((\(n:num).
                          (complex_mul:real^2->real^2->real^2)
                          ((c:num->real^2) (n:num))
                          ((complex_div:real^2->real^2->real^2)
                           ((complex_pow:real^2->num->real^2)
                            (z:real^2)
                           (n:num))
                          ((vector_sub:real^2->real^2->real^2)
                           ((Cx:real->real^2)
                           ((real_of_num:num->real) 1))
                          ((complex_pow:real^2->num->real^2) (z:real^2)
                          (n:num))))) sums
                     (l:real^2->real^2) (z:real^2))
                    ((from:num->num->bool) 1)) [405]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:complex->complex") (LABEL_TAC "+"))),6,5,4,3,9,8,66;
      (!(z:real^2).
           (real_lt:real->real->bool)
           ((vector_norm:real^2->real) (z:real^2))
           ((real_of_num:num->real) 1)
           ==> (summable:(num->bool)->(num->real^2)->bool)
               ((from:num->num->bool) 1)
               (\(n:num).
                    (complex_mul:real^2->real^2->real^2)
                    ((c:num->real^2) (n:num))
                    ((complex_div:real^2->real^2->real^2)
                     ((complex_pow:real^2->num->real^2) (z:real^2)
                     (n:num))
                    ((vector_sub:real^2->real^2->real^2)
                     ((Cx:real->real^2) ((real_of_num:num->real) 1))
                    ((complex_pow:real^2->num->real^2) (z:real^2)
                    (n:num))))))
      ==> (F:bool) [406]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]),6,5,4,3,9,8,405;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!z. norm(z) < &1\n        ==> summable (from 1) (\\n. c(n) * z pow n / (Cx(&1) - z pow n))")
  MP_TAC),6,5,4,3,9,8,10,406;
    ~(~(d = 0) /\ ~(d = 1)) [407]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,7;
    (dirichlet_character d c /\ ~(c = chi_0 d) ==> ~(d = 0) /\ ~(d = 1)) ==> F [408]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,407;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "d:num"; parse_term "c:num->complex"]
     DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL)),6,5,4,3,408;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce nonvanishing of all the nonprincipal characters.                   *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_DIFF_LOGMUL = Miz3_inline.prove
 (`!f a. bounded {f x - Cx(log(&x)) * a | x IN (:num)}
         ==> (!x. &0 <= Re(f x)) ==> &0 <= Re a`,
  ("@binding:100/dirichlet.ml:1821:4:BOUNDED_DIFF_LOGMUL:0", {miz|!f a. (bounded {f x - Cx (log (&x)) * a | x IN (:num)}
==> (forall x. &0 <= Re (f x))
==> &0 <= Re a)
proof
  let f be num->real^2;
  let a be real^2;
  now [sufficient2]
    let B be real;
    assume &0 < B [hyp];
    assume forall x. norm (f x - Cx (log (&x)) * a) <= B [hyp2];
    thus (forall x. &0 <= Re (f x)) ==> &0 <= Re a
    proof
      assume forall x. &0 <= Re (f x) [hyp3];
      now [sufficient4]
        assume Re a < &0 [hyp4];
        thus false
        proof
          (exists n. exp ((B + &1) / --Re a) <= &n) ==> false [sufficient5]
          proof
            assume exists n. exp ((B + &1) / --Re a) <= &n [given2];
            consider n such that exp ((B + &1) / --Re a) <= &n [given_fact] by MESON_TAC, given2;
            abs (Re (f n - Cx (log (&n)) * a)) <= B [first] by ASM_MESON_TAC [COMPLEX_NORM_GE_RE_IM; REAL_LE_TRANS], hyp, hyp2, hyp3, hyp4, given_fact;
            abs (Re (f n - Cx (log (&n)) * a)) <= B ==> false [second]
            proof
              exists y. B / --Re a < y /\ y <= log (&n) [sufficient9]
              proof
                take log (exp ((B + &1) / --Re a));
                thus B / --Re a < log (exp ((B + &1) / --Re a)) by (ASM_SIMP_TAC [LOG_EXP; REAL_NEG_GT0; REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, given_fact;
                thus log (exp ((B + &1) / --Re a)) <= log (&n)
                proof
                  &0 < exp ((B + &1) / --Re a) /\ exp ((B + &1) / --Re a) <= &n [sufficient10] by ASM_REWRITE_TAC [REAL_EXP_POS_LT], given_fact;
                qed by MATCH_MP_TAC LOG_MONO_LE_IMP, sufficient10;
              end;
              B / --Re a < log (&n) [sufficient8] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient9;
              B < log (&n) * --Re a /\ &0 <= Re (f n) [sufficient7] by ASM_SIMP_TAC [GSYM REAL_LT_LDIV_EQ; REAL_NEG_GT0], hyp, hyp2, hyp3, hyp4, given_fact, sufficient8;
              B < abs (Re (f n) - log (&n) * Re a) [sufficient6] by MATCH_MP_TAC
                (REAL_ARITH `B < l * --a /\ &0 <= f ==> B < abs(f - l * a)`), sufficient7;
            qed by REWRITE_TAC [RE_SUB; RE_MUL_CX; REAL_NOT_LE], sufficient6;
          qed by SUBGOAL_THEN `abs(Re(f n - Cx(log(&n)) * a)) <= B` MP_TAC, hyp, hyp2, hyp3, hyp4, given_fact, first, second;
        qed by MP_TAC (ISPEC `exp((B + &1) / --(Re a))` REAL_ARCH_SIMPLE), hyp, hyp2, hyp3, hyp4, sufficient5;
      end;
      ~(Re a < &0) [sufficient3] by DISCH_TAC, hyp, hyp2, hyp3, sufficient4;
    qed by ONCE_REWRITE_TAC [GSYM REAL_NOT_LT], sufficient3;
  end;
  (exists b. &0 < b /\ (forall x. norm (f x - Cx (log (&x)) * a) <= b))
  ==> (forall x. &0 <= Re (f x))
  ==> &0 <= Re a [sufficient] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), sufficient2;
qed by REWRITE_TAC [BOUNDED_POS; SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV], sufficient;
|miz}));;

let LFUNCTION_NONZERO_NONPRINCIPAL = Miz3_inline.prove
 (`!d c. dirichlet_character d c /\ ~(c = chi_0 d)
         ==> ~(Lfunction c = Cx(&0))`,
  ("@binding:100/dirichlet.ml:1841:4:LFUNCTION_NONZERO_NONPRINCIPAL:0", {miz|forall d c.
    dirichlet_character d c /\ ~(c = chi_0 d)
    ==> ~(Lfunction c = Cx (&0))
proof
  let d be num;
  cases;
  suppose d = 0 [case_hyp];
  qed by ASM_MESON_TAC [DIRICHLET_CHARACTER_0], case_hyp;
  suppose ~(d = 0) [case_hyp2];
    FINITE {c | dirichlet_character d c} /\
    (forall a.
         a IN {c | dirichlet_character d c}
         ==> bounded
             {(\x c.
                   vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                   Cx (log (&x)) *
                   (if c = chi_0 d
                    then Cx (&1)
                    else if Lfunction c = Cx (&0)
                         then --Cx (&1)
                         else Cx (&0)))
              x
              a | x IN (:num)}) [first]
    proof
      now [sufficient3]
        let c be num->real^2;
        thus dirichlet_character d c
        ==> bounded
            {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
             Cx (log (&x)) *
             (if c = chi_0 d
              then Cx (&1)
              else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)) | x IN
                                                                           (:num)}
        proof
          cases;
          suppose c = chi_0 d [case_hyp3];
          qed by ASM_SIMP_TAC [COMPLEX_MUL_RID; BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL; LE_1], case_hyp2, case_hyp3;
          suppose ~(c = chi_0 d) [case_hyp4];
            dirichlet_character d c
            ==> bounded
                {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                 Cx (log (&x)) *
                 (if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)) | x IN
                                                                          (:num)} [sufficient4]
            proof
              cases;
              suppose Lfunction c = Cx (&0) [case_hyp5];
                dirichlet_character d c
                ==> bounded
                    {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) + Cx (log (&x)) | x IN
                                                                                    (:num)} [sufficient5] by ASM_MESON_TAC
                  [BOUNDED_DIRICHLET_MANGOLDT_ZERO; BOUNDED_DIRICHLET_MANGOLDT_NONZERO; LE_1], case_hyp2, case_hyp4, case_hyp5;
              qed by ASM_REWRITE_TAC
                [COMPLEX_SUB_RZERO;
                COMPLEX_MUL_RNEG;
                COMPLEX_MUL_RZERO;
                COMPLEX_MUL_RID;
                COMPLEX_SUB_RNEG], case_hyp2, case_hyp4, case_hyp5, sufficient5;
              suppose ~(Lfunction c = Cx (&0)) [case_hyp6];
                dirichlet_character d c
                ==> bounded
                    {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient6] by ASM_MESON_TAC
                  [BOUNDED_DIRICHLET_MANGOLDT_ZERO; BOUNDED_DIRICHLET_MANGOLDT_NONZERO; LE_1], case_hyp2, case_hyp4, case_hyp6;
              qed by ASM_REWRITE_TAC
                [COMPLEX_SUB_RZERO;
                COMPLEX_MUL_RNEG;
                COMPLEX_MUL_RZERO;
                COMPLEX_MUL_RID;
                COMPLEX_SUB_RNEG], case_hyp2, case_hyp4, case_hyp6, sufficient6;
            end;
          qed by ASM_SIMP_TAC [COMPLEX_MUL_RID; BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL; LE_1], case_hyp2, case_hyp4, sufficient4;
        end;
      end;
      forall a.
          dirichlet_character d a
          ==> bounded
              {vsum (1..x) (\n. a n * Cx (mangoldt n / &n)) -
               Cx (log (&x)) *
               (if a = chi_0 d
                then Cx (&1)
                else if Lfunction a = Cx (&0) then --Cx (&1) else Cx (&0)) | 
              x IN
              (:num)} [sufficient2] by X_GEN_TAC (parse_term "c:num->complex"), case_hyp2, sufficient3;
    qed by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM], sufficient2;
    bounded
    {vsum {c | dirichlet_character d c}
     ((\x c.
           vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
           Cx (log (&x)) *
           (if c = chi_0 d
            then Cx (&1)
            else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)))
     x) | x IN (:num)}
    ==> (forall c.
             dirichlet_character d c /\ ~(c = chi_0 d)
             ==> ~(Lfunction c = Cx (&0))) [second]
    proof
      forall x.
          &0 <=
          Re
          (vsum {c | dirichlet_character d c}
          (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))) [first2]
      proof
        let x be num;
        now [sufficient15]
          let n be num;
          thus 1 <= n /\ n <= x
          ==> &0 <=
              (\x'.
                   Re (vsum {c | dirichlet_character d c} (\c. c x')) *
                   mangoldt x' / &x')
              n
          proof
            assume 1 <= n /\ n <= x [hyp];
            &0 <= Re (vsum {c | dirichlet_character d c} (\c. c n)) /\
            &0 <= mangoldt n / &n [sufficient17] by SIMP_TAC
              [DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_POS;
              REAL_LE_DIV;
              REAL_POS;
              MANGOLDT_POS_LE];
            &0 <=
            Re (vsum {c | dirichlet_character d c} (\c. c n)) * mangoldt n / &n [sufficient16] by MATCH_MP_TAC REAL_LE_MUL, sufficient17;
          qed by REWRITE_TAC [], sufficient16;
        end;
        forall p.
            1 <= p /\ p <= x
            ==> &0 <=
                (\x'.
                     Re (vsum {c | dirichlet_character d c} (\c. c x')) *
                     mangoldt x' / &x')
                p [sufficient14] by X_GEN_TAC (parse_term "n:num"), case_hyp2, sufficient15;
        &0 <=
        sum (1..x)
        (\x'.
             Re (vsum {c | dirichlet_character d c} (\c. c x')) *
             mangoldt x' / &x') [sufficient13] by MATCH_MP_TAC SUM_POS_LE_NUMSEG, sufficient14;
        &0 <=
        Re
        (vsum (1..x)
        (\j.
             vsum {c | dirichlet_character d c} (\c. c j) *
             Cx (mangoldt j / &j))) [sufficient12] by SIMP_TAC [RE_VSUM; FINITE_NUMSEG; RE_MUL_CX], case_hyp2, sufficient13;
        &0 <=
        Re
        (vsum (1..x)
        (\j.
             vsum {c | dirichlet_character d c}
             (\c. c j * Cx (mangoldt j / &j)))) [sufficient11] by SIMP_TAC [VSUM_COMPLEX_RMUL; FINITE_DIRICHLET_CHARACTERS], case_hyp2, sufficient12;
        vsum {c | dirichlet_character d c}
        (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) =
        vsum (1..x)
        (\j.
             vsum {c | dirichlet_character d c}
             (\c. c j * Cx (mangoldt j / &j)))
        ==> &0 <=
            Re
            (vsum {c | dirichlet_character d c}
            (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))) [sufficient10] by DISCH_THEN SUBST1_TAC, case_hyp2, sufficient11;
        (FINITE {c | dirichlet_character d c} /\ FINITE (1..x)
         ==> vsum {c | dirichlet_character d c}
             (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) =
             vsum (1..x)
             (\j.
                  vsum {c | dirichlet_character d c}
                  (\c. (\n. c n * Cx (mangoldt n / &n)) j)))
        ==> &0 <=
            Re
            (vsum {c | dirichlet_character d c}
            (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))) [sufficient9] by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS; FINITE_NUMSEG], sufficient10;
      qed by W
        ((o)
           ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) VSUM_SWAP)) (funpow 2 rand))
           snd), case_hyp2, sufficient9;
      &0 <=
      Re
      (vsum {c | dirichlet_character d c}
      (\c.
           if c = chi_0 d
           then Cx (&1)
           else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)))
      ==> (forall c.
               dirichlet_character d c /\ ~(c = chi_0 d)
               ==> ~(Lfunction c = Cx (&0))) [second2]
      proof
        &0 <=
        sum {c | dirichlet_character d c}
        (\x.
             if x = chi_0 d
             then &1
             else if Lfunction x = Cx (&0) then -- &1 else &0)
        ==> (forall c.
                 dirichlet_character d c /\ ~(c = chi_0 d)
                 ==> ~(Lfunction c = Cx (&0))) [sufficient20]
        proof
          assume &0 <=
          sum {c | dirichlet_character d c}
          (\x.
               if x = chi_0 d
               then &1
               else if Lfunction x = Cx (&0) then -- &1 else &0) [hyp2];
          let c be num->real^2;
          assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp3];
          now [sufficient21]
            assume Lfunction c = Cx (&0) [hyp4];
            thus false
            proof
              {chi_0 d, c, (\n. cnj (c n))} SUBSET {c | dirichlet_character d c} [first3]
              proof
                now [branch]
                  let x be num->real^2;
                  assume x = chi_0 d [hyp5];
                  thus dirichlet_character d x by ASM_SIMP_TAC [DIRICHLET_CHARACTER_CHI_0; DIRICHLET_CHARACTER_CNJ], hyp5;
                end;
                now [branch2]
                  let x be num->real^2;
                  assume x = c [hyp6];
                  thus dirichlet_character d x by ASM_SIMP_TAC [DIRICHLET_CHARACTER_CHI_0; DIRICHLET_CHARACTER_CNJ], hyp3, hyp6;
                end;
                now [branch3]
                  let x be num->real^2;
                  assume x = (\n. cnj (c n)) [hyp7];
                  thus dirichlet_character d x by ASM_SIMP_TAC [DIRICHLET_CHARACTER_CHI_0; DIRICHLET_CHARACTER_CNJ], hyp3, hyp7;
                end;
                forall x.
                    x = chi_0 d \/ x = c \/ x = (\n. cnj (c n))
                    ==> dirichlet_character d x [sufficient24] by REPEAT STRIP_TAC, case_hyp2, hyp3, hyp4, branch, branch2, branch3;
              qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY], sufficient24;
              {chi_0 d, c, (\n. cnj (c n))} SUBSET {c | dirichlet_character d c}
              ==> sum {c | dirichlet_character d c}
                  (\x.
                       if x = chi_0 d
                       then &1
                       else if Lfunction x = Cx (&0) then -- &1 else &0) <
                  &0 [second3]
              proof
                sum ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                (\x.
                     if x = chi_0 d
                     then &1
                     else if Lfunction x = Cx (&0) then -- &1 else &0) <=
                &0 /\
                sum {chi_0 d, c, (\n. cnj (c n))}
                (\x.
                     if x = chi_0 d
                     then &1
                     else if Lfunction x = Cx (&0) then -- &1 else &0) <
                &0 [sufficient28]
                proof
                  thus sum ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                  (\x.
                       if x = chi_0 d
                       then &1
                       else if Lfunction x = Cx (&0) then -- &1 else &0) <=
                  &0
                  proof
                    forall x.
                        x IN
                        {c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))}
                        ==> &0 <=
                            --(if x = chi_0 d
                               then &1
                               else if Lfunction x = Cx (&0) then -- &1 else &0) [sufficient36] by (SIMP_TAC [IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN REAL_ARITH_TAC), case_hyp2, hyp3, hyp4;
                    forall x.
                        x IN
                        {c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))}
                        ==> &0 <=
                            (\x.
                                 --(if x = chi_0 d
                                    then &1
                                    else if Lfunction x = Cx (&0) then -- &1 else &0))
                            x [sufficient35] by SIMP_TAC [FINITE_DIRICHLET_CHARACTERS; FINITE_DIFF], case_hyp2, hyp3, hyp4, sufficient36;
                    &0 <=
                    sum ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                    (\x.
                         --(if x = chi_0 d
                            then &1
                            else if Lfunction x = Cx (&0) then -- &1 else &0)) [sufficient34] by MATCH_MP_TAC SUM_POS_LE, sufficient35;
                    &0 <=
                    --sum
                      ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                      (\x.
                           if x = chi_0 d
                           then &1
                           else if Lfunction x = Cx (&0) then -- &1 else &0) [sufficient33] by REWRITE_TAC [GSYM SUM_NEG], sufficient34;
                  qed by MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= --x ==> x <= &0")), sufficient33;
                  thus sum {chi_0 d, c, (\n. cnj (c n))}
                  (\x.
                       if x = chi_0 d
                       then &1
                       else if Lfunction x = Cx (&0) then -- &1 else &0) <
                  &0
                  proof
                    ~(chi_0 d = (\n. cnj (c n))) [fact]
                    proof
                      (\c n. cnj (c n)) (chi_0 d) = (\c n. cnj (c n)) (\n. cnj (c n))
                      ==> false [sufficient32] by (REWRITE_TAC [CNJ_CNJ; FUN_EQ_THM; CNJ_CHI_0] THEN ASM_REWRITE_TAC [GSYM FUN_EQ_THM; ETA_AX]), case_hyp2, hyp3, hyp4;
                    qed by DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "(\\c n:num. cnj(c n))"))), case_hyp2, hyp3, hyp4, sufficient32;
                    ~(c = (\n. cnj (c n))) [fact2]
                    proof
                      ~((\n. cnj (c n)) = c) [sufficient31] by (REWRITE_TAC [GSYM REAL_CNJ; FUN_EQ_THM] THEN ASM_MESON_TAC [LFUNCTION_NONZERO_REAL]), case_hyp2, hyp3, hyp4, fact;
                    qed by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient31;
                    (dirichlet_character d c /\ ~(c = chi_0 d)
                     ==> Lfunction (\n. cnj (c n)) = cnj (Lfunction c))
                    ==> (if chi_0 d = (\n. cnj (c n))
                         then if c = (\n. cnj (c n)) then &1 + &0 else -- &1 + &1 + &0
                         else &1 +
                              (if c = (\n. cnj (c n))
                               then (if Lfunction (\n. cnj (c n)) = Cx (&0)
                                     then -- &1
                                     else &0) +
                                    &0
                               else -- &1 +
                                    (if Lfunction (\n. cnj (c n)) = Cx (&0)
                                     then -- &1
                                     else &0) +
                                    &0)) <
                        &0 [sufficient30] by (ASM_SIMP_TAC [CNJ_EQ_CX] THEN REAL_ARITH_TAC), case_hyp2, hyp3, hyp4, fact, fact2;
                    (if chi_0 d = (\n. cnj (c n))
                     then if c = (\n. cnj (c n)) then &1 + &0 else -- &1 + &1 + &0
                     else &1 +
                          (if c = (\n. cnj (c n))
                           then (if Lfunction (\n. cnj (c n)) = Cx (&0) then -- &1 else &0) +
                                &0
                           else -- &1 +
                                (if Lfunction (\n. cnj (c n)) = Cx (&0) then -- &1 else &0) +
                                &0)) <
                    &0 [sufficient29] by MP_TAC
                      (SPECL [parse_term "d:num"; parse_term "c:num->complex"] LFUNCTION_CNJ), case_hyp2, hyp3, hyp4, fact, fact2, sufficient30;
                  qed by ASM_SIMP_TAC
                    [SUM_CLAUSES; FINITE_INSERT; IN_INSERT; NOT_IN_EMPTY; FINITE_RULES], case_hyp2, hyp3, hyp4, sufficient29;
                end;
                sum ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                (\x.
                     if x = chi_0 d
                     then &1
                     else if Lfunction x = Cx (&0) then -- &1 else &0) +
                sum {chi_0 d, c, (\n. cnj (c n))}
                (\x.
                     if x = chi_0 d
                     then &1
                     else if Lfunction x = Cx (&0) then -- &1 else &0) <
                &0 [sufficient27] by MATCH_MP_TAC (REAL_ARITH (parse_term "s <= &0 /\\ t < &0 ==> s + t < &0")), sufficient28;
                (forall f.
                     sum {c | dirichlet_character d c} f =
                     sum
                     ({c | dirichlet_character d c} DIFF {chi_0 d, c, (\n. cnj (c n))})
                     f +
                     sum {chi_0 d, c, (\n. cnj (c n))} f)
                ==> sum {c | dirichlet_character d c}
                    (\x.
                         if x = chi_0 d
                         then &1
                         else if Lfunction x = Cx (&0) then -- &1 else &0) <
                    &0 [sufficient26] by DISCH_THEN (fun th -> REWRITE_TAC [th]), case_hyp2, hyp3, hyp4, sufficient27;
                (FINITE {c | dirichlet_character d c}
                 ==> (forall f.
                          sum {c | dirichlet_character d c} f =
                          sum
                          ({c | dirichlet_character d c} DIFF
                           {chi_0 d, c, (\n. cnj (c n))})
                          f +
                          sum {chi_0 d, c, (\n. cnj (c n))} f))
                ==> sum {c | dirichlet_character d c}
                    (\x.
                         if x = chi_0 d
                         then &1
                         else if Lfunction x = Cx (&0) then -- &1 else &0) <
                    &0 [sufficient25] by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS], sufficient26;
              qed by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"{a,b,c} SUBSET s\\n     ==> FINITE s\\n         ==> !f. sum s f = sum (s DIFF {a,b,c}) f + sum {a,b,c} f\"),\n      (then_\n         (then_\n            (then_ (then_ (REPEAT STRIP_TAC) (CONV_TAC SYM_CONV))\n               (MATCH_MP_TAC SUM_UNION_EQ)) (ASM_REWRITE_TAC []))\n         (ASM SET_TAC []))) in\nDISCH_THEN ((o) MP_TAC (MATCH_MP lemma))", case_hyp2, hyp3, hyp4, sufficient25;
              sum {c | dirichlet_character d c}
              (\x.
                   if x = chi_0 d
                   then &1
                   else if Lfunction x = Cx (&0) then -- &1 else &0) <
              &0 [sufficient23] by SUBGOAL_THEN
                (parse_term
                   "{chi_0 d,c,(\\n. cnj(c n))} SUBSET {c | dirichlet_character d c}")
                MP_TAC, case_hyp2, hyp3, hyp4, first3, second3;
              ~(sum {c | dirichlet_character d c}
                (\x.
                     if x = chi_0 d
                     then &1
                     else if Lfunction x = Cx (&0) then -- &1 else &0) <
                &0)
              ==> false [sufficient22] by REWRITE_TAC [], sufficient23;
            qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_NOT_LT])), case_hyp2, hyp2, hyp3, hyp4, sufficient22;
          end;
        qed by STRIP_TAC, case_hyp2, hyp2, hyp3, sufficient21;
        &0 <=
        sum {c | dirichlet_character d c}
        (\x.
             if x = chi_0 d
             then Re (Cx (&1))
             else if Lfunction x = Cx (&0)
                  then Re (--Cx (&1))
                  else Re (Cx (&0)))
        ==> (forall c.
                 dirichlet_character d c /\ ~(c = chi_0 d)
                 ==> ~(Lfunction c = Cx (&0))) [sufficient19] by REWRITE_TAC [RE_NEG; RE_CX], sufficient20;
        &0 <=
        sum {c | dirichlet_character d c}
        (\x.
             Re
             (if x = chi_0 d
              then Cx (&1)
              else if Lfunction x = Cx (&0) then --Cx (&1) else Cx (&0)))
        ==> (forall c.
                 dirichlet_character d c /\ ~(c = chi_0 d)
                 ==> ~(Lfunction c = Cx (&0))) [sufficient18] by REPLICATE_TAC 2 (ONCE_REWRITE_TAC [COND_RAND]), case_hyp2, sufficient19;
      qed by SIMP_TAC [RE_VSUM; FINITE_DIRICHLET_CHARACTERS], case_hyp2, sufficient18;
      ((forall x.
            &0 <=
            Re
            (vsum {c | dirichlet_character d c}
            (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))))
       ==> &0 <=
           Re
           (vsum {c | dirichlet_character d c}
           (\c.
                if c = chi_0 d
                then Cx (&1)
                else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0))))
      ==> (forall c.
               dirichlet_character d c /\ ~(c = chi_0 d)
               ==> ~(Lfunction c = Cx (&0))) [sufficient8] by ANTS_TAC, case_hyp2, first2, second2;
      bounded
      {vsum {c | dirichlet_character d c}
       (\c. vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
       Cx (log (&x)) *
       vsum {c | dirichlet_character d c}
       (\c.
            if c = chi_0 d
            then Cx (&1)
            else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)) | x IN
                                                                         (:num)}
      ==> (forall c.
               dirichlet_character d c /\ ~(c = chi_0 d)
               ==> ~(Lfunction c = Cx (&0))) [sufficient7] by DISCH_THEN ((o) MP_TAC (MATCH_MP BOUNDED_DIFF_LOGMUL)), case_hyp2, sufficient8;
    qed by SIMP_TAC [VSUM_SUB; FINITE_DIRICHLET_CHARACTERS; VSUM_COMPLEX_LMUL], case_hyp2, sufficient7;
    (FINITE {c | dirichlet_character d c} /\
     (forall a.
          a IN {c | dirichlet_character d c}
          ==> bounded
              {(\x c.
                    vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                    Cx (log (&x)) *
                    (if c = chi_0 d
                     then Cx (&1)
                     else if Lfunction c = Cx (&0)
                          then --Cx (&1)
                          else Cx (&0)))
               x
               a | x IN (:num)})
     ==> bounded
         {vsum {c | dirichlet_character d c}
          ((\x c.
                vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
                Cx (log (&x)) *
                (if c = chi_0 d
                 then Cx (&1)
                 else if Lfunction c = Cx (&0) then --Cx (&1) else Cx (&0)))
          x) | x IN (:num)})
    ==> (forall c.
             dirichlet_character d c /\ ~(c = chi_0 d)
             ==> ~(Lfunction c = Cx (&0))) [sufficient] by ANTS_TAC, case_hyp2, first, second;
  qed by MP_TAC
    (ISPECL
       [parse_term
          "\\x c. vsum(1..x) (\\n. c n * Cx(mangoldt n / &n)) -\n           Cx(log(&x)) *\n           (if c = chi_0 d then Cx(&1)\n            else if Lfunction c = Cx(&0) then --Cx(&1)\n            else Cx(&0))";
       parse_term "(:num)";
       parse_term "{c | dirichlet_character d c}"] BOUNDED_SUMS_IMAGES), case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence derive our boundedness result for all nonprincipal characters.      *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_DIRICHLET_MANGOLDT_NONPRINCIPAL = Miz3_inline.prove
 (`!d c.
      dirichlet_character d c /\ ~(c = chi_0 d)
      ==> bounded { vsum(1..x) (\n. c n * Cx(mangoldt n / &n)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1931:4:BOUNDED_DIRICHLET_MANGOLDT_NONPRINCIPAL:0", {miz|!d c. (dirichlet_character d c /\ ~(c = chi_0 d)
==> bounded
    {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)})
proof
  let d be num;
  let c be num->real^2;
  assume dirichlet_character d c /\ ~(c = chi_0 d) [hyp];
  exists d.
      dirichlet_character d c /\
      ~(c = chi_0 d) /\
      ~(Lfunction c = Cx (&0)) [sufficient] by (EXISTS_TAC `d:num` THEN ASM_MESON_TAC [LFUNCTION_NONZERO_NONPRINCIPAL]), hyp;
qed by MATCH_MP_TAC BOUNDED_DIRICHLET_MANGOLDT_NONZERO, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main sum result.                                                *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_SUM_OVER_DIRICHLET_CHARACTERS = Miz3_inline.prove
 (`!d l. 1 <= d /\ coprime(l,d)
         ==> bounded { vsum {c | dirichlet_character d c}
                            (\c. c(l) *
                                 vsum(1..x) (\n. c n * Cx (mangoldt n / &n))) -
                       Cx(log(&x)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1943:4:BOUNDED_SUM_OVER_DIRICHLET_CHARACTERS:0", {miz|!d l. (1 <= d /\ coprime (l,d)
==> bounded
    {vsum {c | dirichlet_character d c}
     (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
     Cx (log (&x)) | x IN (:num)})
proof
  let d l be num;
  assume 1 <= d /\ coprime (l,d) [hyp];
  1 <= d [part] by MESON_TAC, hyp;
  coprime (l,d) [part2] by MESON_TAC, hyp;
  forall x.
      Cx (log (&x)) =
      vsum {c | dirichlet_character d c}
      (\c. if c = chi_0 d then Cx (log (&x)) else Cx (&0)) [first] by (SIMP_TAC [VSUM_DELTA; GSYM COMPLEX_VEC_0] THEN REWRITE_TAC [IN_ELIM_THM; DIRICHLET_CHARACTER_CHI_0]), part, part2;
  bounded
  {vsum {c | dirichlet_character d c}
   (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
   vsum {c | dirichlet_character d c}
   (\c. if c = chi_0 d then Cx (log (&x)) else Cx (&0)) | x IN (:num)} [second]
  proof
    now [sufficient4]
      let c be num->real^2;
      thus dirichlet_character d c
      ==> bounded
          {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) -
           (if c = chi_0 d then Cx (log (&x)) else Cx (&0)) | x IN (:num)}
      proof
        assume dirichlet_character d c [hyp2];
        cases;
        suppose c = chi_0 d [case_hyp];
          bounded
          {vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) - Cx (log (&x)) | 
          x IN
          (:num)} [fact] by MATCH_MP BOUNDED_DIRICHLET_MANGOLDT_PRINCIPAL, part;
          bounded
          {vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) - Cx (log (&x)) | 
          x IN
          (:num)}
          ==> bounded
              {chi_0 d l * vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) -
               Cx (log (&x)) | x IN (:num)} [sufficient6] by part2 from ASM_REWRITE_TAC [chi_0; COMPLEX_MUL_LID];
          bounded
          {chi_0 d l * vsum (1..x) (\n. chi_0 d n * Cx (mangoldt n / &n)) -
           Cx (log (&x)) | x IN (:num)} [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
        qed by ASM_REWRITE_TAC [], part, part2, hyp2, case_hyp, sufficient5;
        suppose ~(c = chi_0 d) [case_hyp2];
          now [first2]
            let b be real;
            assume &0 < b [hyp3];
            assume forall x. norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b [hyp4];
            thus &0 < b by ASM_REWRITE_TAC [COMPLEX_NORM_MUL], part, part2, hyp2, case_hyp2, hyp3, hyp4;
          end;
          now [second2]
            let x be num;
            let b be real;
            assume &0 < b [hyp5];
            assume forall x. norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b [hyp6];
            thus norm (c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b
            proof
              norm (c l) <= &1 [sufficient18] by (FIRST_ASSUM (fun th -> SIMP_TAC [MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN REAL_ARITH_TAC), part, part2, hyp2, case_hyp2, hyp5, hyp6;
              &0 <= norm (c l) /\
              norm (c l) <= &1 /\
              &0 <= norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) /\
              norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b [sufficient17] by ASM_REWRITE_TAC [NORM_POS_LE], part, part2, hyp2, case_hyp2, hyp5, hyp6, sufficient18;
              norm (c l) * norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
              &1 * b [sufficient16] by MATCH_MP_TAC REAL_LE_MUL2, sufficient17;
              norm (c l) * norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b [sufficient15] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], part, part2, hyp2, case_hyp2, hyp5, hyp6, sufficient16;
            qed by ASM_REWRITE_TAC [COMPLEX_NORM_MUL], part, part2, hyp2, case_hyp2, hyp5, hyp6, sufficient15;
          end;
          forall b.
              &0 < b /\
              (forall x.
                   norm (vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <= b)
              ==> &0 < b /\
                  (forall x.
                       norm (c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) <=
                       b) [sufficient14] by REPEAT STRIP_TAC, part, part2, hyp2, case_hyp2, first2, second2;
          forall b.
              &0 < b /\
              (forall x.
                   x IN
                   IMAGE (\x. vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))
                   {x | x IN (:num)}
                   ==> norm x <= b)
              ==> &0 < b /\
                  (forall x.
                       x IN
                       IMAGE
                       (\x. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))
                       {x | x IN (:num)}
                       ==> norm x <= b) [sufficient13] by REWRITE_TAC [FORALL_IN_IMAGE; IN_ELIM_THM; IN_UNIV], sufficient14;
          forall b.
              &0 < b /\
              (forall x.
                   x IN
                   {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)}
                   ==> norm x <= b)
              ==> &0 < b /\
                  (forall x.
                       x IN
                       {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                             (:num)}
                       ==> norm x <= b) [sufficient12] by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient13;
          (exists b.
               &0 < b /\
               (forall x.
                    x IN
                    {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)}
                    ==> norm x <= b))
          ==> (exists b.
                   &0 < b /\
                   (forall x.
                        x IN
                        {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN
                                                                              (:num)}
                        ==> norm x <= b)) [sufficient11] by MATCH_MP_TAC MONO_EXISTS, sufficient12;
          bounded {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)}
          ==> bounded
              {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient10] by REWRITE_TAC [BOUNDED_POS], sufficient11;
          (dirichlet_character d c /\ ~(c = chi_0 d)
           ==> bounded
               {vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)})
          ==> bounded
              {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient9] by ASM_REWRITE_TAC [], part, part2, hyp2, case_hyp2, sufficient10;
          bounded
          {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) | x IN (:num)} [sufficient8] by MP_TAC
            (SPECL [`d:num`; `c:num->complex`]
               BOUNDED_DIRICHLET_MANGOLDT_NONPRINCIPAL), part, part2, hyp2, case_hyp2, sufficient9;
          bounded
          {c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)) - Cx (&0) | x IN
                                                                          (:num)} [sufficient7] by REWRITE_TAC [COMPLEX_SUB_RZERO], sufficient8;
        qed by ASM_REWRITE_TAC [], part, part2, hyp2, case_hyp2, sufficient7;
      end;
    end;
    forall a.
        dirichlet_character d a
        ==> bounded
            {a l * vsum (1..x) (\n. a n * Cx (mangoldt n / &n)) -
             (if a = chi_0 d then Cx (log (&x)) else Cx (&0)) | x IN (:num)} [sufficient3] by X_GEN_TAC `c:num->complex`, part, part2, sufficient4;
    FINITE {c | dirichlet_character d c} /\
    (forall a.
         a IN {c | dirichlet_character d c}
         ==> bounded
             {(\x'.
                   x' l * vsum (1..x) (\n. x' n * Cx (mangoldt n / &n)) -
                   (if x' = chi_0 d then Cx (log (&x)) else Cx (&0)))
              a | x IN (:num)}) [sufficient2] by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM], sufficient3;
    bounded
    {vsum {c | dirichlet_character d c}
     (\x'.
          x' l * vsum (1..x) (\n. x' n * Cx (mangoldt n / &n)) -
          (if x' = chi_0 d then Cx (log (&x)) else Cx (&0))) | x IN (:num)} [sufficient] by MATCH_MP_TAC BOUNDED_SUMS_IMAGES, sufficient2;
  qed by SIMP_TAC [GSYM VSUM_SUB; FINITE_DIRICHLET_CHARACTERS], part, part2, sufficient;
qed by SUBGOAL_THEN
  `!x. Cx(log(&x)) =
                        vsum {c | dirichlet_character d c}
                             (\c. if c = chi_0 d then Cx(log(&x)) else Cx(&0))`
  (fun th -> ONCE_REWRITE_TAC [th]), part, part2, first, second;
|miz}));;

let DIRICHLET_MANGOLDT = Miz3_inline.prove
 (`!d k. 1 <= d /\ coprime(k,d)
         ==> bounded { Cx(&(phi d)) * vsum {n | n IN 1..x /\ (n == k) (mod d)}
                                           (\n. Cx(mangoldt n / &n)) -
                       Cx(log(&x)) | x IN (:num)}`,
  ("@binding:100/dirichlet.ml:1978:4:DIRICHLET_MANGOLDT:0", {miz|!d k. (1 <= d /\ coprime (k,d)
==> bounded
    {Cx (&(phi d)) *
     vsum {n | n IN 1..x /\ (n == k) (mod d)}
     (\n. Cx (mangoldt n / &n)) -
     Cx (log (&x)) | x IN (:num)})
proof
  let d k be num;
  assume 1 <= d /\ coprime (k,d) [hyp];
  exists l. (k * l == 1) (mod d) [first] by ASM_MESON_TAC [CONG_SOLVE], hyp;
  now [second]
    let l be num;
    assume (k * l == 1) (mod d) [hyp2];
    thus bounded
    {Cx (&(phi d)) *
     vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
     Cx (log (&x)) | x IN (:num)}
    proof
      1 <= d /\ coprime (l,d) [first2]
      proof
        (k * l == 1) (mod d) ==> coprime (l,d) [sufficient3] by CONV_TAC NUMBER_RULE, hyp;
        coprime (l,d) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp2;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient2;
      bounded
      {vsum {c | dirichlet_character d c}
       (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
       Cx (log (&x)) | x IN (:num)}
      ==> bounded
          {Cx (&(phi d)) *
           vsum {n | n IN 1..x /\ (n == k) (mod d)}
           (\n. Cx (mangoldt n / &n)) -
           Cx (log (&x)) | x IN (:num)} [second2]
      proof
        forall x.
            x IN (:num)
            ==> vsum {c | dirichlet_character d c}
                (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
                Cx (log (&x)) =
                Cx (&(phi d)) *
                vsum {n | n IN 1..x /\ (n == k) (mod d)}
                (\n. Cx (mangoldt n / &n)) -
                Cx (log (&x)) [sufficient6]
        proof
          let x be num;
          now [sufficient16]
            let n be num;
            thus 1 <= n /\ n <= x
            ==> (\j.
                     vsum {c | dirichlet_character d c}
                     (\x. x l * x j * Cx (mangoldt j / &j)))
                n =
                (\n.
                     if (n == k) (mod d)
                     then Cx (&(phi d)) * Cx (mangoldt n / &n)
                     else vec 0)
                n
            proof
              assume 1 <= n /\ n <= x [hyp3];
              (l * n == 1) (mod d) <=> (n == k) (mod d) [first3]
              proof
                (k * l == 1) (mod d) ==> ((l * n == 1) (mod d) <=> (n == k) (mod d)) [sufficient23] by CONV_TAC NUMBER_RULE, hyp, hyp3;
              qed by MATCH_MP_TAC, sufficient23, hyp2;
              (if (n == k) (mod d) then Cx (&(phi d)) else Cx (&0)) *
              Cx (mangoldt n / &n) =
              (if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [second3]
              proof
                cases;
                suppose (n == k) (mod d) [case_hyp];
                qed by REWRITE_TAC, case_hyp;
                suppose ~(n == k) (mod d) [case_hyp2];
                qed by ASM_REWRITE_TAC [COMPLEX_MUL_LZERO; COMPLEX_VEC_0], case_hyp2;
              end;
              (if (l * n == 1) (mod d) then Cx (&(phi d)) else Cx (&0)) *
              Cx (mangoldt n / &n) =
              (if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient22] by SUBGOAL_THEN `(l * n == 1) (mod d) <=> (n == k) (mod d)`
                SUBST1_TAC, hyp, hyp2, hyp3, first3, second3;
              vsum {c | dirichlet_character d c} (\x. x (l * n)) *
              Cx (mangoldt n / &n) =
              (if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient21] by ASM_SIMP_TAC [DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS], hyp, hyp2, hyp3, sufficient22;
              vsum {c | dirichlet_character d c}
              (\x. x (l * n) * Cx (mangoldt n / &n)) =
              (if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient20] by SIMP_TAC [VSUM_COMPLEX_RMUL; FINITE_DIRICHLET_CHARACTERS], hyp, hyp2, hyp3, sufficient21;
              (forall c m n. dirichlet_character d c ==> c m * c n = c (m * n))
              ==> vsum {c | dirichlet_character d c}
                  (\x. x (l * n) * Cx (mangoldt n / &n)) =
                  (if (n == k) (mod d)
                   then Cx (&(phi d)) * Cx (mangoldt n / &n)
                   else vec 0) [sufficient19] by DISCH_THEN (K ALL_TAC), hyp, hyp2, hyp3, sufficient20;
              (forall c m n. dirichlet_character d c ==> c m * c n = c (m * n))
              ==> vsum {c | dirichlet_character d c}
                  (\x. (x l * x n) * Cx (mangoldt n / &n)) =
                  (if (n == k) (mod d)
                   then Cx (&(phi d)) * Cx (mangoldt n / &n)
                   else vec 0) [sufficient18] by SIMP_TAC [IN_ELIM_THM], hyp, hyp2, hyp3, sufficient19;
              vsum {c | dirichlet_character d c}
              (\x. (x l * x n) * Cx (mangoldt n / &n)) =
              (if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient17] by MP_TAC (GSYM (SPEC `d:num` DIRICHLET_CHARACTER_MUL)), hyp, hyp2, hyp3, sufficient18;
            qed by REWRITE_TAC [COMPLEX_MUL_ASSOC], sufficient17;
          end;
          forall x'.
              1 <= x' /\ x' <= x
              ==> (\j.
                       vsum {c | dirichlet_character d c}
                       (\x. x l * x j * Cx (mangoldt j / &j)))
                  x' =
                  (\n.
                       if (n == k) (mod d)
                       then Cx (&(phi d)) * Cx (mangoldt n / &n)
                       else vec 0)
                  x' [sufficient15] by X_GEN_TAC `n:num`, hyp, hyp2, sufficient16;
          vsum (1..x)
          (\j.
               vsum {c | dirichlet_character d c}
               (\x. x l * x j * Cx (mangoldt j / &j))) =
          vsum (1..x)
          (\n.
               if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient14] by MATCH_MP_TAC VSUM_EQ_NUMSEG, sufficient15;
          vsum {c | dirichlet_character d c}
          (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
          vsum (1..x)
          (\j.
               vsum {c | dirichlet_character d c}
               (\x. x l * x j * Cx (mangoldt j / &j)))
          ==> vsum {c | dirichlet_character d c}
              (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
              vsum (1..x)
              (\n.
                   if (n == k) (mod d)
                   then Cx (&(phi d)) * Cx (mangoldt n / &n)
                   else vec 0) [sufficient13] by DISCH_THEN SUBST1_TAC, hyp, hyp2, sufficient14;
          (FINITE {c | dirichlet_character d c} /\ FINITE (1..x)
           ==> vsum {c | dirichlet_character d c}
               (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
               vsum (1..x)
               (\j.
                    vsum {c | dirichlet_character d c}
                    (\x. (\x'. x l * x x' * Cx (mangoldt x' / &x')) j)))
          ==> vsum {c | dirichlet_character d c}
              (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
              vsum (1..x)
              (\n.
                   if (n == k) (mod d)
                   then Cx (&(phi d)) * Cx (mangoldt n / &n)
                   else vec 0) [sufficient12] by REWRITE_TAC [FINITE_DIRICHLET_CHARACTERS; FINITE_NUMSEG], sufficient13;
          vsum {c | dirichlet_character d c}
          (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
          vsum (1..x)
          (\n.
               if (n == k) (mod d)
               then Cx (&(phi d)) * Cx (mangoldt n / &n)
               else vec 0) [sufficient11] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) VSUM_SWAP)) lhand) snd), hyp, hyp2, sufficient12;
          vsum {c | dirichlet_character d c}
          (\x'. vsum (1..x) (\x. x' l * x' x * Cx (mangoldt x / &x))) =
          vsum {n | n IN 1..x /\ (n == k) (mod d)}
          (\x'. Cx (&(phi d)) * Cx (mangoldt x' / &x')) [sufficient10] by SIMP_TAC [VSUM_RESTRICT_SET; FINITE_NUMSEG], hyp, hyp2, sufficient11;
          vsum {c | dirichlet_character d c}
          (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) =
          Cx (&(phi d)) *
          vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) [sufficient9] by SIMP_TAC [GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; FINITE_RESTRICT], hyp, hyp2, sufficient10;
          (-)
          (vsum {c | dirichlet_character d c}
          (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n)))) =
          (-)
          (Cx (&(phi d)) *
           vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n))) [sufficient8] by AP_TERM_TAC, sufficient9;
          vsum {c | dirichlet_character d c}
          (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
          Cx (log (&x)) =
          Cx (&(phi d)) *
          vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
          Cx (log (&x)) [sufficient7] by AP_THM_TAC, hyp, hyp2, sufficient8;
        qed by DISCH_THEN (K ALL_TAC), hyp, hyp2, sufficient7;
        {vsum {c | dirichlet_character d c}
         (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
         Cx (log (&x)) | x IN (:num)} =
        {Cx (&(phi d)) *
         vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
         Cx (log (&x)) | x IN (:num)} [sufficient5] by MATCH_MP_TAC
          (SET_RULE
             `(!x. x IN s ==> f x = g x) ==> {f x | x IN s} = {g x | x IN s}`), sufficient6;
        bounded
        {vsum {c | dirichlet_character d c}
         (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
         Cx (log (&x)) | x IN (:num)} <=>
        bounded
        {Cx (&(phi d)) *
         vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
         Cx (log (&x)) | x IN (:num)} [sufficient4] by AP_TERM_TAC, sufficient5;
      qed by MATCH_MP_TAC EQ_IMP, sufficient4;
      (1 <= d /\ coprime (l,d)
       ==> bounded
           {vsum {c | dirichlet_character d c}
            (\c. c l * vsum (1..x) (\n. c n * Cx (mangoldt n / &n))) -
            Cx (log (&x)) | x IN (:num)})
      ==> bounded
          {Cx (&(phi d)) *
           vsum {n | n IN 1..x /\ (n == k) (mod d)}
           (\n. Cx (mangoldt n / &n)) -
           Cx (log (&x)) | x IN (:num)} [sufficient] by ANTS_TAC, hyp, hyp2, first2, second2;
    qed by MP_TAC
      (SPECL [`d:num`; `l:num`]
         BOUNDED_SUM_OVER_DIRICHLET_CHARACTERS), hyp, hyp2, sufficient;
  end;
qed by SUBGOAL_THEN `?l. (k * l == 1) (mod d)` CHOOSE_TAC, hyp, first, second;
|miz}));;

let DIRICHLET_MANGOLDT_EXPLICIT = Miz3_inline.prove
 (`!d k. 1 <= d /\ coprime (k,d)
         ==> ?B. &0 < B /\
                 !x. abs(sum {n | n IN 1..x /\ (n == k) (mod d)}
                             (\n. mangoldt n / &n) -
                         log(&x) / &(phi d)) <= B`,
  ("@binding:100/dirichlet.ml:2010:4:DIRICHLET_MANGOLDT_EXPLICIT:0", {miz|!d k. (1 <= d /\ coprime (k,d)
==> (exists B.
         &0 < B /\
         (forall x.
              abs
              (sum {n | n IN 1..x /\ (n == k) (mod d)}
               (\n. mangoldt n / &n) -
               log (&x) / &(phi d)) <=
              B)))
proof
  let d k be num;
  assume 1 <= d /\ coprime (k,d) [hyp];
  bounded
  {Cx (&(phi d)) *
   vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
   Cx (log (&x)) | x IN (:num)} [fact] by MATCH_MP DIRICHLET_MANGOLDT, hyp;
  now [sufficient5]
    let B be real;
    assume &0 < B [hyp2];
    assume forall x.
        abs
        (&(phi d) *
         sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
         log (&x)) <=
        B [hyp3];
    thus exists B.
        &0 < B /\
        (forall x.
             abs
             (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
              log (&x) / &(phi d)) <=
             B)
    proof
      take B / &(phi d);
      now [sufficient7]
        let n be num;
        thus abs
        (sum {n' | n' IN 1..n /\ (n' == k) (mod d)} (\n. mangoldt n / &n) -
         log (&n) / &(phi d)) *
        &(phi d) <=
        B
        proof
          abs
          (&(phi d) *
           (sum {n' | n' IN 1..n /\ (n' == k) (mod d)} (\n. mangoldt n / &n) -
            log (&n) / &(phi d))) <=
          B [sufficient10] by ASM_SIMP_TAC
            [REAL_SUB_LDISTRIB;
            REAL_DIV_LMUL;
            LE_1;
            PHI_LOWERBOUND_1_STRONG;
            REAL_OF_NUM_EQ], hyp, hyp3;
          abs
          ((sum {n' | n' IN 1..n /\ (n' == k) (mod d)} (\n. mangoldt n / &n) -
            log (&n) / &(phi d)) *
           &(phi d)) <=
          B [sufficient9] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient10;
          abs
          (sum {n' | n' IN 1..n /\ (n' == k) (mod d)} (\n. mangoldt n / &n) -
           log (&n) / &(phi d)) *
          abs (&(phi d)) <=
          B [sufficient8] by REWRITE_TAC [GSYM REAL_ABS_MUL], sufficient9;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_ABS_NUM], hyp, hyp2, hyp3, sufficient8;
      end;
      forall x.
          abs
          (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
           log (&x) / &(phi d)) *
          &(phi d) <=
          B [sufficient6] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, sufficient7;
    qed by ASM_SIMP_TAC
      [REAL_LT_DIV;
      REAL_OF_NUM_LT;
      LE_1;
      PHI_LOWERBOUND_1_STRONG;
      REAL_LE_RDIV_EQ], hyp, hyp2, hyp3, sufficient6;
  end;
  (exists b.
       &0 < b /\
       (forall x.
            abs
            (&(phi d) *
             sum {n | n IN 1..x /\ (n == k) (mod d)}
             (\n. mangoldt n / &n) -
             log (&x)) <=
            b))
  ==> (exists B.
           &0 < B /\
           (forall x.
                abs
                (sum {n | n IN 1..x /\ (n == k) (mod d)}
                 (\n. mangoldt n / &n) -
                 log (&x) / &(phi d)) <=
                B)) [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), hyp, sufficient5;
  (exists b.
       &0 < b /\
       (forall x.
            norm
            (Cx (&(phi d)) *
             vsum {n | n IN 1..x /\ (n == k) (mod d)}
             (\n. Cx (mangoldt n / &n)) -
             Cx (log (&x))) <=
            b))
  ==> (exists B.
           &0 < B /\
           (forall x.
                abs
                (sum {n | n IN 1..x /\ (n == k) (mod d)}
                 (\n. mangoldt n / &n) -
                 log (&x) / &(phi d)) <=
                B)) [sufficient3] by SIMP_TAC
    [VSUM_CX;
    FINITE_RESTRICT;
    FINITE_NUMSEG;
    GSYM CX_SUB;
    GSYM CX_MUL;
    COMPLEX_NORM_CX], hyp, sufficient4;
  (exists b.
       &0 < b /\
       (forall x.
            x IN
            {Cx (&(phi d)) *
             vsum {n | n IN 1..x /\ (n == k) (mod d)}
             (\n. Cx (mangoldt n / &n)) -
             Cx (log (&x)) | x IN (:num)}
            ==> norm x <= b))
  ==> (exists B.
           &0 < B /\
           (forall x.
                abs
                (sum {n | n IN 1..x /\ (n == k) (mod d)}
                 (\n. mangoldt n / &n) -
                 log (&x) / &(phi d)) <=
                B)) [sufficient2] by SIMP_TAC [SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV], hyp, sufficient3;
  bounded
  {Cx (&(phi d)) *
   vsum {n | n IN 1..x /\ (n == k) (mod d)} (\n. Cx (mangoldt n / &n)) -
   Cx (log (&x)) | x IN (:num)}
  ==> (exists B.
           &0 < B /\
           (forall x.
                abs
                (sum {n | n IN 1..x /\ (n == k) (mod d)}
                 (\n. mangoldt n / &n) -
                 log (&x) / &(phi d)) <=
                B)) [sufficient] by REWRITE_TAC [BOUNDED_POS], sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let DIRICHLET_STRONG = Miz3_inline.prove
 (`!d k. 1 <= d /\ coprime(k,d)
         ==> ?B. &0 < B /\
                 !x. abs(sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
                             (\p. log(&p) / &p) -
                         log(&x) / &(phi d)) <= B`,
  ("@binding:100/dirichlet.ml:2032:4:DIRICHLET_STRONG:0", {miz|!d k. (1 <= d /\ coprime (k,d)
==> (exists B.
         &0 < B /\
         (forall x.
              abs
              (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
               (\p. log (&p) / &p) -
               log (&x) / &(phi d)) <=
              B)))
proof
  let d k be num;
  assume 1 <= d /\ coprime (k,d) [hyp];
  now [sufficient]
    let B be real;
    assume &0 < B [hyp2];
    assume forall x.
        abs
        (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
         log (&x) / &(phi d)) <=
        B [hyp3];
    thus exists B.
        &0 < B /\
        (forall x.
             abs
             (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
              (\p. log (&p) / &p) -
              log (&x) / &(phi d)) <=
             B)
    proof
      take B + &3;
      thus &0 < B + &3 by ASM_REAL_ARITH_TAC, hyp2;
      thus forall x.
          abs
          (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
           (\p. log (&p) / &p) -
           log (&x) / &(phi d)) <=
          B + &3
      proof
        let x be num;
        abs
        (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
         log (&x) / &(phi d)) <=
        B [fact] by SPEC `x:num`, hyp3;
        ({n | n IN 1..x /\ (n == k) (mod d)} SUBSET 1..x
         ==> abs
             (sum {n | n IN 1..x /\ (n == k) (mod d)} (\d. mangoldt d / &d) -
              sum {p | prime p /\ p IN {n | n IN 1..x /\ (n == k) (mod d)}}
              (\p. log (&p) / &p)) <=
             &3)
        ==> abs
            (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
             sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
             (\p. log (&p) / &p)) <=
            &3 [sufficient4] by (SIMP_TAC [SUBSET; IN_ELIM_THM] THEN REWRITE_TAC [CONJ_ACI]), hyp, hyp2;
        abs
        (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
         sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p)) <=
        &3 [sufficient3] by MP_TAC
          (SPECL
             [`x:num`; `{n | n IN 1..x /\ (n == k) (mod d)}`]
             MERTENS_MANGOLDT_VERSUS_LOG), hyp, hyp2, sufficient4;
        abs
        (sum {n | n IN 1..x /\ (n == k) (mod d)} (\n. mangoldt n / &n) -
         log (&x) / &(phi d)) <=
        B
        ==> abs
            (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
             (\p. log (&p) / &p) -
             log (&x) / &(phi d)) <=
            B + &3 [sufficient2] by MATCH_MP_TAC
          (REAL_ARITH
             `abs(x - y) <= a ==> abs(x - z) <= b ==> abs(y - z) <= b + a`), sufficient3;
      qed by MATCH_MP_TAC, sufficient2, fact;
    end;
  end;
qed by FIRST_ASSUM
  ((o) (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)
     (MATCH_MP DIRICHLET_MANGOLDT_EXPLICIT)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ignore the density details and prove the main result.                     *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET = Miz3_inline.prove
 (`!d k. 1 <= d /\ coprime(k,d)
         ==> INFINITE {p | prime p /\ (p == k) (mod d)}`,
  ("@binding:100/dirichlet.ml:2053:4:DIRICHLET:0", {miz|!d k. (1 <= d /\ coprime (k,d) ==> INFINITE {p | prime p /\ (p == k) (mod d)})
proof
  now [sufficient2]
    let k d be num;
    assume 1 <= d [hyp];
    assume coprime (k,d) [hyp2];
    assume FINITE {p | prime p /\ (p == k) (mod d)} [hyp3];
    thus false
    proof
      now [sufficient5]
        let n be num;
        thus ~(forall x. prime x /\ (x == k) (mod d) ==> x <= n)
        proof
          now [sufficient6]
            assume forall x. prime x /\ (x == k) (mod d) ==> x <= n [hyp4];
            thus false
            proof
              now [sufficient9]
                let B be real;
                assume &0 < B [hyp5];
                assume forall x.
                    abs
                    (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
                     (\p. log (&p) / &p) -
                     log (&x) / &(phi d)) <=
                    B [hyp6];
                thus false
                proof
                  now [sufficient12]
                    let m be num;
                    thus ~(exp
                      (&(phi d) *
                       (&1 +
                        B +
                        sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                        (\p. log (&p) / &p))) <=
                      &m /\
                      n <= m /\
                      1 <= m)
                    proof
                      now [sufficient13]
                        assume exp
                        (&(phi d) *
                         (&1 +
                          B +
                          sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                          (\p. log (&p) / &p))) <=
                        &m [hyp7];
                        assume n <= m [hyp8];
                        assume 1 <= m [hyp9];
                        thus false
                        proof
                          abs
                          (sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p) -
                           log (&m) / &(phi d)) <=
                          B [fact] by SPEC `m:num`, hyp6;
                          forall x.
                              (1 <= x /\ x <= n) /\ prime x /\ (x == k) (mod d) <=>
                              (1 <= x /\ x <= m) /\ prime x /\ (x == k) (mod d) [sufficient24]
                          proof
                            let x be num;
                            (1 <= x /\ x <= n) /\ prime x /\ (x == k) (mod d)
                            ==> (1 <= x /\ x <= m) /\ prime x /\ (x == k) (mod d) [forward] by (ASM_SIMP_TAC [] THEN ASM_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp8, hyp9;
                            (1 <= x /\ x <= m) /\ prime x /\ (x == k) (mod d)
                            ==> (1 <= x /\ x <= n) /\ prime x /\ (x == k) (mod d) [backward] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp8, hyp9;
                          qed by EQ_TAC, forward, backward;
                          {p | p IN 1..n /\ prime p /\ (p == k) (mod d)} =
                          {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} [sufficient23] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG], sufficient24;
                          sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)} =
                          sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} [sufficient22] by AP_TERM_TAC, sufficient23;
                          sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p) =
                          sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p) [sufficient21] by AP_THM_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp8, hyp9, sufficient22;
                          exp
                          (&(phi d) *
                           (&1 +
                            B +
                            sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                            (\p. log (&p) / &p))) =
                          exp
                          (&(phi d) *
                           (&1 +
                            B +
                            sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)}
                            (\p. log (&p) / &p))) [sufficient20] by REPLICATE_TAC 4 AP_TERM_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp8, hyp9, sufficient21;
                          exp
                          (&(phi d) *
                           (&1 +
                            B +
                            sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)}
                            (\p. log (&p) / &p))) <=
                          &m [sufficient19] by FIRST_X_ASSUM
                            ((o) MATCH_MP_TAC
                               (MATCH_MP (REAL_ARITH `x <= a ==> x = y ==> y <= a`))), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, sufficient20;
                          exp
                          (&(phi d) *
                           (&1 +
                            B +
                            sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)}
                            (\p. log (&p) / &p))) <=
                          exp (log (&m)) [sufficient18] by ASM_SIMP_TAC [EXP_LOG; REAL_OF_NUM_LT; LE_1], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, sufficient19;
                          &(phi d) *
                          (&1 +
                           B +
                           sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p)) <=
                          log (&m) [sufficient17] by ONCE_REWRITE_TAC [GSYM REAL_EXP_MONO_LE], sufficient18;
                          (&1 +
                           B +
                           sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p)) *
                          &(phi d) <=
                          log (&m) [sufficient16] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient17;
                          log (&m) / &(phi d) <
                          &1 +
                          B +
                          sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p)
                          ==> false [sufficient15] by ASM_SIMP_TAC
                            [REAL_NOT_LT;
                            REAL_LE_RDIV_EQ;
                            PHI_LOWERBOUND_1_STRONG;
                            REAL_OF_NUM_LT;
                            LE_1], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, sufficient16;
                          abs
                          (sum {p | p IN 1..m /\ prime p /\ (p == k) (mod d)} (\p. log (&p) / &p) -
                           log (&m) / &(phi d)) <=
                          B
                          ==> false [sufficient14] by DISCH_THEN
                            ((o) MP_TAC
                               (MATCH_MP (REAL_ARITH `abs(x - y) <= b ==> y < &1 + b + x`))), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, sufficient15;
                        qed by MATCH_MP_TAC, sufficient14, fact;
                      end;
                    qed by STRIP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient13;
                  end;
                  forall n'.
                      ~(exp
                        (&(phi d) *
                         (&1 +
                          B +
                          sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                          (\p. log (&p) / &p))) <=
                        &n' /\
                        n <= n' /\
                        1 <= n') [sufficient11] by X_GEN_TAC `m:num`, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient12;
                  (exists n'.
                       max
                       (exp
                       (&(phi d) *
                        (&1 +
                         B +
                         sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                         (\p. log (&p) / &p))))
                       (max (&n) (&1)) <=
                       &n')
                  ==> false [sufficient10] by REWRITE_TAC [NOT_EXISTS_THM; REAL_MAX_LE; REAL_OF_NUM_LE], sufficient11;
                qed by MP_TAC
                  (SPEC
                     `max (exp(&(phi d) *
                            (&1 + B + sum {p | p IN 1..n /\ prime p /\ (p == k) (mod d)}
                                          (\p. log(&p) / &p))))
                        (max (&n) (&1))`
                     REAL_ARCH_SIMPLE), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
              end;
              ~(exists B.
                    &0 < B /\
                    (forall x.
                         abs
                         (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
                          (\p. log (&p) / &p) -
                          log (&x) / &(phi d)) <=
                         B)) [sufficient8] by DISCH_THEN (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, hyp4, sufficient9;
              (1 <= d /\ coprime (k,d)
               ==> (exists B.
                        &0 < B /\
                        (forall x.
                             abs
                             (sum {p | p IN 1..x /\ prime p /\ (p == k) (mod d)}
                              (\p. log (&p) / &p) -
                              log (&x) / &(phi d)) <=
                             B)))
              ==> false [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient8;
            qed by MP_TAC (SPECL [`d:num`; `k:num`] DIRICHLET_STRONG), hyp, hyp2, hyp3, hyp4, sufficient7;
          end;
        qed by DISCH_TAC, hyp, hyp2, hyp3, sufficient6;
      end;
      forall a. ~(forall x. prime x /\ (x == k) (mod d) ==> x <= a) [sufficient4] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, sufficient5;
      (exists a.
           forall x.
               x IN {p | prime p /\ (p == k) (mod d)} ==> (\n. n) x <= a)
      ==> false [sufficient3] by REWRITE_TAC [IN_ELIM_THM; NOT_EXISTS_THM], sufficient4;
    qed by FIRST_ASSUM
      ((o) ((o) MP_TAC (SPEC `\n:num. n`))
         (MATCH_MP UPPER_BOUND_FINITE_SET)), hyp, hyp2, hyp3, sufficient3;
  end;
  forall d k.
      1 <= d /\ coprime (k,d)
      ==> ~FINITE {p | prime p /\ (p == k) (mod d)} [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [INFINITE], sufficient;
|miz}));;

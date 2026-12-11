(* ========================================================================= *)
(* The Bernstein-Yang "divstep" iteration for gcd, modular inverse etc.      *)
(*            https://gcd.cr.yp.to/safegcd-20190413.pdf                      *)
(* ========================================================================= *)

needs "Library/iter.ml";;
needs "Library/integer.ml";;

(* ------------------------------------------------------------------------- *)
(* The core divstep iteration for integers f and g (section 8, page 21).     *)
(* Here d is a real number, to allow possibilities like d = 1/2.             *)
(* ------------------------------------------------------------------------- *)

let divstep = new_definition
  `divstep(d:real,f:int,g:int) =
        if d > &0 /\ g rem &2 = &1
        then &1 - d, g, (g - f) div &2
        else &1 + d, f, (g + (g rem &2) * f) div &2`;;

(* ------------------------------------------------------------------------- *)
(* As remarked in 8.2, page 22, we can subdivide into separate operations.   *)
(* ------------------------------------------------------------------------- *)

let divstep1 = new_definition
  `divstep1(d:real,f:int,g:int) =
        if d > &0 /\ g rem &2 = &1
        then --d, g, --f
        else d, f, g`;;

let divstep2 = new_definition
 `divstep2(d:real,f:int,g:int) =
        &1 + d,f,(g + (g rem &2) * f) div &2`;;

let DIVSTEP1_DIVSTEP2 = Miz3_inline.prove
 (`!d f g.
        f rem &2 = &1
        ==> (divstep2 o divstep1) (d,f,g) = divstep (d,f,g)`,
  ("@binding:Divstep/divstep.ml:34:4:DIVSTEP1_DIVSTEP2:0", {miz|forall d f g.
    f rem &2 = &1 ==> (divstep2 o divstep1) (d,f,g) = divstep (d,f,g)
proof
  let d be real;
  let f g be int;
  assume f rem &2 = &1 [hyp];
  divstep2 (if d > &0 /\ g rem &2 = &1 then --d,g,--f else d,f,g) =
  (if d > &0 /\ g rem &2 = &1
   then &1 - d,g,(g - f) div &2
   else &1 + d,f,(g + g rem &2 * f) div &2) [sufficient]
  proof
    cases;
    suppose d > &0 /\ g rem &2 = &1 [case_hyp];
      &1 + --d = &1 - d /\
      (--f + (if (&1 :int) = &0 then &0 else abs (&2) - (&1 :int)) * g) div
      &2 =
      (g - f) div &2 [sufficient3]
      proof
        thus &1 + --d = &1 - d by INT_ARITH_TAC, hyp, case_hyp;
        thus (--f + (if (&1 :int) = &0 then &0 else abs (&2) - (&1 :int)) * g) div
        &2 =
        (g - f) div &2
        proof
          (div) (--f + &1 * g) = (div) (g - f) [sufficient5] by (AP_TERM_TAC THEN INT_ARITH_TAC), hyp, case_hyp;
          (--f + &1 * g) div &2 = (g - f) div &2 [sufficient4] by AP_THM_TAC, hyp, case_hyp, sufficient5;
        qed by CONV_TAC INT_REDUCE_CONV, hyp, case_hyp, sufficient4;
      end;
      &1 + --d,g,(--f + --f rem &2 * g) div &2 = &1 - d,g,(g - f) div &2 [sufficient2] by ASM_REWRITE_TAC [INT_REM_LNEG; PAIR_EQ], hyp, case_hyp, sufficient3;
      divstep2 (--d,g,--f) =
      (if true
       then &1 - d,g,(g - f) div &2
       else &1 + d,f,(g + g rem &2 * f) div &2) [reduced] by ASM_REWRITE_TAC [divstep2], hyp, case_hyp, sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(d > &0 /\ g rem &2 = &1) [case_hyp2];
    qed by ASM_REWRITE_TAC [divstep2], case_hyp2;
  end;
qed by ASM_REWRITE_TAC [o_THM; divstep1; divstep], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Invariants: f stays odd, g stays zero if hit, the gcds stay the same.     *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_STAYS_ODD = Miz3_inline.prove
 (`!d f g d' f' g'.
        f rem &2 = &1 /\
        divstep(d,f,g) = d',f',g'
        ==> f' rem &2 = &1`,
  ("@binding:Divstep/divstep.ml:48:4:DIVSTEP_STAYS_ODD:0", {miz|forall d f g d' f' g'.
    f rem &2 = &1 /\ divstep (d,f,g) = d',f',g' ==> f' rem &2 = &1 by (REWRITE_TAC [divstep] THEN MESON_TAC [PAIR_EQ]);
|miz}));;

let DIVSTEP_STAYS_ZERO = Miz3_inline.prove
 (`!d f g d' f' g'.
        g = &0 /\
        divstep(d,f,g) = d',f',g'
        ==> g' = &0`,
  ("@binding:Divstep/divstep.ml:55:4:DIVSTEP_STAYS_ZERO:0", {miz|forall d f g d' f' g'. g = &0 /\ divstep (d,f,g) = d',f',g' ==> g' = &0
proof
  forall d f g d' f' g'.
      g = (&0 :int)
      ==> &1 + d,f,((&0 :int) + (&0 :int) * f) div &2 = d',f',g'
      ==> g' = (&0 :int) [sufficient] by (REWRITE_TAC [INT_MUL_LZERO; INT_ADD_LID; INT_DIV_ZERO; PAIR_EQ] THEN MESON_TAC []);
qed by SIMP_TAC [divstep; IMP_CONJ; INT_REM_ZERO; INT_OF_NUM_EQ; ARITH_EQ], sufficient;
|miz}));;

let DIVSTEP_MAINTAINS_GCD = Miz3_inline.prove
 (`!d f g d' f' g'.
        f rem &2 = &1 /\
        divstep(d,f,g) = d',f',g'
        ==> gcd(f',g') = gcd(f,g)`,
  ("@binding:Divstep/divstep.ml:64:4:DIVSTEP_MAINTAINS_GCD:0", {miz|!(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
    (divstep:real#int#int->real#int#int) ((d:real),(f:int),(g:int)) =
    (d':real),(f':int),(g':int)
    ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [1]
proof
  !(d:real) (d':real) (f':int) (g':int) (f:int) (g:int).
      (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
      (divstep:real#int#int->real#int#int) ((d:real),(f:int),(g:int)) =
      (d':real),(f':int),(g':int)
      ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [2]
  proof
    let d d' be real;
    let f' g' f g be int;
    (divstep:real#int#int->real#int#int) ((d:real),(f:int),(g:int)) =
    (d':real),(f':int),(g':int)
    ==> (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [3]
    proof
      assume (divstep:real#int#int->real#int#int)
             ((d:real),(f:int),(g:int)) =
             (d':real),(f':int),(g':int) [4];
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [5];
      (real_gt:real->real->bool) (d:real) ((real_of_num:num->real)0) /\
      (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
      ==> (real_sub:real->real->real) ((real_of_num:num->real)1)
          (d:real),
          (g:int),
          (int_sub:int->int->int) (g:int) (f:int) div
          (int_of_num:num->int)2 =
          (d':real),(f':int),(g':int)
      ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [6]
      proof
        assume (real_gt:real->real->bool) (d:real)
               ((real_of_num:num->real)0) /\
               (g:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1 [7];
        !(d:int).
            ((int_divides:int->int->bool) (d:int) (g:int) /\
             (int_divides:int->int->bool) (d:int)
             ((int_sub:int->int->int) (g:int) (f:int))) =
            ((int_divides:int->int->bool) (d:int) (f:int) /\
             (int_divides:int->int->bool) (d:int) (g:int)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),5,7;
        (int_gcd:int#int->int)
        ((g:int),(int_sub:int->int->int) (g:int) (f:int)) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),5,7,8;
        (int_gcd:int#int->int)
        ((g:int),
         (int_sub:int->int->int) (g:int) (f:int) div
         (int_of_num:num->int)2) =
        (int_gcd:int#int->int)
        ((g:int),(int_sub:int->int->int) (g:int) (f:int))
        ==> (int_gcd:int#int->int)
            ((g:int),
             (int_sub:int->int->int) (g:int) (f:int) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),5,7,9;
        ((int_sub:int->int->int) ((int_of_num:num->int)1)
         ((int_of_num:num->int)1) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0
         ==> (int_gcd:int#int->int)
             ((g:int),
              (int_sub:int->int->int) (g:int) (f:int) div
              (int_of_num:num->int)2) =
             (int_gcd:int#int->int)
             ((g:int),(int_sub:int->int->int) (g:int) (f:int)))
        ==> (int_gcd:int#int->int)
            ((g:int),
             (int_sub:int->int->int) (g:int) (f:int) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),5,7,10;
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
        ==> ((g:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_sub:int->int->int)
             ((g:int) rem (int_of_num:num->int)2)
             ((f:int) rem (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((g:int),
                  (int_sub:int->int->int) (g:int) (f:int) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((g:int),(int_sub:int->int->int) (g:int) (f:int)))
        ==> (int_gcd:int#int->int)
            ((g:int),
             (int_sub:int->int->int) (g:int) (f:int) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,7,11;
        ((g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
         (int_sub:int->int->int) ((g:int) rem (int_of_num:num->int)2)
         ((f:int) rem (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0
         ==> (int_gcd:int#int->int)
             ((g:int),
              (int_sub:int->int->int) (g:int) (f:int) div
              (int_of_num:num->int)2) =
             (int_gcd:int#int->int)
             ((g:int),(int_sub:int->int->int) (g:int) (f:int)))
        ==> (int_gcd:int#int->int)
            ((g:int),
             (int_sub:int->int->int) (g:int) (f:int) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "g:int") INT_REM_2_CASES)),5,7,12;
        ((g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
         (int_sub:int->int->int) (g:int) (f:int) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0
         ==> (int_gcd:int#int->int)
             ((g:int),
              (int_sub:int->int->int) (g:int) (f:int) div
              (int_of_num:num->int)2) =
             (int_gcd:int#int->int)
             ((g:int),(int_sub:int->int->int) (g:int) (f:int)))
        ==> (int_gcd:int#int->int)
            ((g:int),
             (int_sub:int->int->int) (g:int) (f:int) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM; GSYM INT_ADD_REM]),5,7,13;
        (int_gcd:int#int->int)
        ((g:int),
         (int_sub:int->int->int) (g:int) (f:int) div
         (int_of_num:num->int)2) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. m rem &2 = &1 /\\\\ n rem &2 = &0 ==> gcd(m,n div &2) = gcd(m,n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (FIRST_X_ASSUM\n                                       ((o) MP_TAC\n                                          (GEN_REWRITE_RULE I [INT_REM_EQ_0]))))\n                                 (REWRITE_TAC\n                                    [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]))\n                              (DISCH_THEN\n                                 (fun th ->\n                                    GEN_REWRITE_TAC (funpow 3 RAND_CONV)\n                                      [SYM th]))) (MATCH_MP_TAC INT_GCD_EQ))\n                        GEN_TAC)\n                     (MATCH_MP_TAC\n                        (INTEGER_RULE\n                           (parse_term\n                              \"coprime(k:int,m)\\n      ==> (d divides m /\\\\ d divides p <=>\\n           d divides m /\\\\ d divides (k * p))\"))))\n                  (MP_TAC\n                     (SPECL [parse_term \"m:int\"; parse_term \"&2:int\"]\n                        INT_DIVISION_SIMP))) (ASM_REWRITE_TAC []))\n            (SPEC_TAC ((parse_term \"&2:int\"), (parse_term \"p:int\"))))\n         (CONV_TAC INTEGER_RULE))) in\nW ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) lemma)) lhand) snd)"),5,7,14;
        (real_sub:real->real->real) ((real_of_num:num->real)1) (d:real) =
        (d':real) /\
        (g:int) = (f':int) /\
        (int_sub:int->int->int) (g:int) (f:int) div
        (int_of_num:num->int)2 =
        (g':int)
        ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),5,7,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_EQ]),5,7,16;
      ~((real_gt:real->real->bool) (d:real) ((real_of_num:num->real)0) /\
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
      ==> (real_add:real->real->real) ((real_of_num:num->real)1)
          (d:real),
          (f:int),
          (int_add:int->int->int) (g:int)
          ((int_mul:int->int->int) ((g:int) rem (int_of_num:num->int)2)
          (f:int)) div
          (int_of_num:num->int)2 =
          (d':real),(f':int),(g':int)
      ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [17]
      proof
        assume ~((real_gt:real->real->bool) (d:real)
               ((real_of_num:num->real)0) /\
               (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1) [18];
        ~((real_gt:real->real->bool) (d:real)
          ((real_of_num:num->real)0) /\
          (int_of_num:num->int)0 = (int_of_num:num->int)1)
        ==> ((int_add:int->int->int) ((int_of_num:num->int)0)
             ((int_mul:int->int->int) ((int_of_num:num->int)0) (f:int) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int) ((int_of_num:num->int)0)
                  (f:int)) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int) ((int_of_num:num->int)0)
                  (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int) ((int_of_num:num->int)0) (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [19]
        proof
          assume ~((real_gt:real->real->bool) (d:real)
                   ((real_of_num:num->real)0) /\
                   (int_of_num:num->int)0 = (int_of_num:num->int)1) [20];
          !(d:int).
              ((int_divides:int->int->bool) (d:int) (f:int) /\
               (int_divides:int->int->bool) (d:int)
               ((int_add:int->int->int) (g:int)
               ((int_of_num:num->int)0))) =
              ((int_divides:int->int->bool) (d:int) (f:int) /\
               (int_divides:int->int->bool) (d:int) (g:int)) [21]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),5,20;
          (int_gcd:int#int->int)
          ((f:int),
           (int_add:int->int->int) (g:int) ((int_of_num:num->int)0)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),5,20,21;
          (int_gcd:int#int->int)
          ((f:int),
           (int_add:int->int->int) (g:int) ((int_of_num:num->int)0) div
           (int_of_num:num->int)2) =
          (int_gcd:int#int->int)
          ((f:int),
           (int_add:int->int->int) (g:int) ((int_of_num:num->int)0))
          ==> (int_gcd:int#int->int)
              ((f:int),
               (int_add:int->int->int) (g:int) ((int_of_num:num->int)0) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),5,20,22;
          ((int_add:int->int->int) ((int_of_num:num->int)0)
           ((int_of_num:num->int)0 rem (int_of_num:num->int)2) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)0
           ==> (int_gcd:int#int->int)
               ((f:int),
                (int_add:int->int->int) (g:int)
                ((int_of_num:num->int)0) div
                (int_of_num:num->int)2) =
               (int_gcd:int#int->int)
               ((f:int),
                (int_add:int->int->int) (g:int)
                ((int_of_num:num->int)0)))
          ==> (int_gcd:int#int->int)
              ((f:int),
               (int_add:int->int->int) (g:int) ((int_of_num:num->int)0) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),5,20,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_LID]),5,20,24;
        ~((real_gt:real->real->bool) (d:real)
          ((real_of_num:num->real)0) /\
          (int_of_num:num->int)1 = (int_of_num:num->int)1)
        ==> ((int_add:int->int->int) ((int_of_num:num->int)1)
             ((int_mul:int->int->int) ((int_of_num:num->int)1) (f:int) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  (f:int)) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int) ((int_of_num:num->int)1) (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [25]
        proof
          assume ~((real_gt:real->real->bool) (d:real)
                   ((real_of_num:num->real)0) /\
                   (int_of_num:num->int)1 = (int_of_num:num->int)1) [26];
          !(d:int).
              ((int_divides:int->int->bool) (d:int) (f:int) /\
               (int_divides:int->int->bool) (d:int)
               ((int_add:int->int->int) (g:int) (f:int))) =
              ((int_divides:int->int->bool) (d:int) (f:int) /\
               (int_divides:int->int->bool) (d:int) (g:int)) [27]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),5,26;
          (int_gcd:int#int->int)
          ((f:int),(int_add:int->int->int) (g:int) (f:int)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),5,26,27;
          (int_gcd:int#int->int)
          ((f:int),
           (int_add:int->int->int) (g:int) (f:int) div
           (int_of_num:num->int)2) =
          (int_gcd:int#int->int)
          ((f:int),(int_add:int->int->int) (g:int) (f:int))
          ==> (int_gcd:int#int->int)
              ((f:int),
               (int_add:int->int->int) (g:int) (f:int) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),5,26,28;
          ((int_add:int->int->int) ((int_of_num:num->int)1)
           ((int_of_num:num->int)1) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)0
           ==> (int_gcd:int#int->int)
               ((f:int),
                (int_add:int->int->int) (g:int) (f:int) div
                (int_of_num:num->int)2) =
               (int_gcd:int#int->int)
               ((f:int),(int_add:int->int->int) (g:int) (f:int)))
          ==> (int_gcd:int#int->int)
              ((f:int),
               (int_add:int->int->int) (g:int) (f:int) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [30]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC INT_REDUCE_CONV),5,26,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_MUL_LZERO; INT_MUL_LID]),5,26,30;
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
        ==> ((int_add:int->int->int)
             ((g:int) rem (int_of_num:num->int)2)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
              (f:int) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int)
                   ((g:int) rem (int_of_num:num->int)2)
                  (f:int)) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int)
                   ((g:int) rem (int_of_num:num->int)2)
                  (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
             (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (TRY (DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC))),5,18,19,25;
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)0 \/
        (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
        ==> ((f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_add:int->int->int)
             ((g:int) rem (int_of_num:num->int)2)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
              (f:int) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int)
                   ((g:int) rem (int_of_num:num->int)2)
                  (f:int)) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((f:int),
                  (int_add:int->int->int) (g:int)
                  ((int_mul:int->int->int)
                   ((g:int) rem (int_of_num:num->int)2)
                  (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
             (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,18,31;
        ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
         (int_add:int->int->int) ((g:int) rem (int_of_num:num->int)2)
         ((int_mul:int->int->int) ((g:int) rem (int_of_num:num->int)2)
          (f:int) rem
          (int_of_num:num->int)2) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0
         ==> (int_gcd:int#int->int)
             ((f:int),
              (int_add:int->int->int) (g:int)
              ((int_mul:int->int->int)
               ((g:int) rem (int_of_num:num->int)2)
              (f:int)) div
              (int_of_num:num->int)2) =
             (int_gcd:int#int->int)
             ((f:int),
              (int_add:int->int->int) (g:int)
              ((int_mul:int->int->int)
               ((g:int) rem (int_of_num:num->int)2)
              (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
             (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [33]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "g:int") INT_REM_2_CASES)),5,18,32;
        ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
         (int_add:int->int->int) (g:int)
         ((int_mul:int->int->int) ((g:int) rem (int_of_num:num->int)2)
         (f:int)) rem
         (int_of_num:num->int)2 =
         (int_of_num:num->int)0
         ==> (int_gcd:int#int->int)
             ((f:int),
              (int_add:int->int->int) (g:int)
              ((int_mul:int->int->int)
               ((g:int) rem (int_of_num:num->int)2)
              (f:int)) div
              (int_of_num:num->int)2) =
             (int_gcd:int#int->int)
             ((f:int),
              (int_add:int->int->int) (g:int)
              ((int_mul:int->int->int)
               ((g:int) rem (int_of_num:num->int)2)
              (f:int))))
        ==> (int_gcd:int#int->int)
            ((f:int),
             (int_add:int->int->int) (g:int)
             ((int_mul:int->int->int)
              ((g:int) rem (int_of_num:num->int)2)
             (f:int)) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [34]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM; GSYM INT_ADD_REM]),5,18,33;
        (int_gcd:int#int->int)
        ((f:int),
         (int_add:int->int->int) (g:int)
         ((int_mul:int->int->int) ((g:int) rem (int_of_num:num->int)2)
         (f:int)) div
         (int_of_num:num->int)2) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [35]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. m rem &2 = &1 /\\\\ n rem &2 = &0 ==> gcd(m,n div &2) = gcd(m,n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (FIRST_X_ASSUM\n                                       ((o) MP_TAC\n                                          (GEN_REWRITE_RULE I [INT_REM_EQ_0]))))\n                                 (REWRITE_TAC\n                                    [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]))\n                              (DISCH_THEN\n                                 (fun th ->\n                                    GEN_REWRITE_TAC (funpow 3 RAND_CONV)\n                                      [SYM th]))) (MATCH_MP_TAC INT_GCD_EQ))\n                        GEN_TAC)\n                     (MATCH_MP_TAC\n                        (INTEGER_RULE\n                           (parse_term\n                              \"coprime(k:int,m)\\n      ==> (d divides m /\\\\ d divides p <=>\\n           d divides m /\\\\ d divides (k * p))\"))))\n                  (MP_TAC\n                     (SPECL [parse_term \"m:int\"; parse_term \"&2:int\"]\n                        INT_DIVISION_SIMP))) (ASM_REWRITE_TAC []))\n            (SPEC_TAC ((parse_term \"&2:int\"), (parse_term \"p:int\"))))\n         (CONV_TAC INTEGER_RULE))) in\nW ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) lemma)) lhand) snd)"),5,18,34;
        (real_add:real->real->real) ((real_of_num:num->real)1) (d:real) =
        (d':real) /\
        (f:int) = (f':int) /\
        (int_add:int->int->int) (g:int)
        ((int_mul:int->int->int) ((g:int) rem (int_of_num:num->int)2)
        (f:int)) div
        (int_of_num:num->int)2 =
        (g':int)
        ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),5,18,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PAIR_EQ]),5,18,36;
      (if (real_gt:real->real->bool) (d:real)
          ((real_of_num:num->real)0) /\
          (g:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       then (real_sub:real->real->real) ((real_of_num:num->real)1)
            (d:real),
            (g:int),
            (int_sub:int->int->int) (g:int) (f:int) div
            (int_of_num:num->int)2
       else (real_add:real->real->real) ((real_of_num:num->real)1)
            (d:real),
            (f:int),
            (int_add:int->int->int) (g:int)
            ((int_mul:int->int->int)
             ((g:int) rem (int_of_num:num->int)2)
            (f:int)) div
            (int_of_num:num->int)2) =
      (d':real),(f':int),(g':int)
      ==> (int_gcd:int#int->int) ((f':int),(g':int)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [37]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [divstep]))),5,4,37;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sizes; cf the remarks on p22.                                             *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_RANGE_2SCOMPLEMENT = Miz3_inline.prove
 (`!B d f g d' f' g'.
        divstep(d,f,g) = d',f',g' /\
        --B <= f /\ f < B /\
        --B <= g /\ g < B
        ==> --B <= f' /\ f' < B /\
            --B <= g' /\ g' < B`,
  ("@binding:Divstep/divstep.ml:99:4:DIVSTEP_RANGE_2SCOMPLEMENT:0", {miz|forall B d f g d' f' g'.
    divstep (d,f,g) = d',f',g' /\
    --B <= f /\
    f < B /\
    --B <= g /\
    g < B
    ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B
proof
  let B be int;
  let d be real;
  let f g be int;
  let d' be real;
  let f' g' be int;
  assume divstep (d,f,g) = d',f',g' /\ --B <= f /\ f < B /\ --B <= g /\ g < B [hyp];
  divstep (d,f,g) = d',f',g' [part] by MESON_TAC, hyp;
  --B <= f [part2] by MESON_TAC, hyp;
  f < B [part3] by MESON_TAC, hyp;
  --B <= g [part4] by MESON_TAC, hyp;
  g < B [part5] by MESON_TAC, hyp;
  (if d > &0 /\ g rem &2 = &1
   then &1 - d,g,(g - f) div &2
   else &1 + d,f,(g + g rem &2 * f) div &2) =
  d',f',g'
  ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B [sufficient]
  proof
    cases;
    suppose d > &0 /\ g rem &2 = &1 [case_hyp];
      --B <= g /\ g < B /\ --B <= (g - f) div &2 /\ (g - f) div &2 < B [sufficient3] by (ASM_SIMP_TAC
        [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH `&0:int < &2`] THEN ASM_INT_ARITH_TAC), part2, part3, part4, part5, case_hyp;
      &1 - d = d' /\ g = f' /\ (g - f) div &2 = g'
      ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B [sufficient2] by DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM)), part2, part3, part4, part5, case_hyp, sufficient3;
      &1 - d,g,(g - f) div &2 = d',f',g'
      ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B [reduced] by REWRITE_TAC [PAIR_EQ], sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(d > &0 /\ g rem &2 = &1) [case_hyp2];
      &2 * --B <= g + &0 * f /\ g + &0 * f < &2 * B [first] by ASM_INT_ARITH_TAC, part4, part5;
      &2 * --B <= g + &1 * f /\ g + &1 * f < &2 * B [second] by ASM_INT_ARITH_TAC, part2, part3, part4, part5;
      &2 * --B <= g + g rem &2 * f /\ g + g rem &2 * f < &2 * B [sufficient6] by DISJ_CASES_THEN SUBST1_TAC (SPEC `g:int` INT_REM_2_CASES), part2, part3, part4, part5, case_hyp2, first, second;
      --B <= f /\
      f < B /\
      --B <= (g + g rem &2 * f) div &2 /\
      (g + g rem &2 * f) div &2 < B [sufficient5] by ASM_SIMP_TAC
        [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH `&0:int < &2`], part2, part3, part4, part5, case_hyp2, sufficient6;
      &1 + d = d' /\ f = f' /\ (g + g rem &2 * f) div &2 = g'
      ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B [sufficient4] by DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM)), part2, part3, part4, part5, case_hyp2, sufficient5;
      &1 + d,f,(g + g rem &2 * f) div &2 = d',f',g'
      ==> --B <= f' /\ f' < B /\ --B <= g' /\ g' < B [reduced2] by REWRITE_TAC [PAIR_EQ], sufficient4;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [divstep])), part, part2, part3, part4, part5, sufficient;
|miz}));;

let DIVSTEP_RANGE_SIGNMAGNITUDE = Miz3_inline.prove
 (`!B d f g d' f' g'.
        divstep(d,f,g) = d',f',g' /\
        --B < f /\ f < B /\
        --B < g /\ g < B
        ==> --B < f' /\ f' < B /\
            --B < g' /\ g' < B`,
  ("@binding:Divstep/divstep.ml:115:4:DIVSTEP_RANGE_SIGNMAGNITUDE:0", {miz|forall B d f g d' f' g'.
    divstep (d,f,g) = d',f',g' /\ --B < f /\ f < B /\ --B < g /\ g < B
    ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B
proof
  let B be int;
  let d be real;
  let f g be int;
  let d' be real;
  let f' g' be int;
  assume divstep (d,f,g) = d',f',g' /\ --B < f /\ f < B /\ --B < g /\ g < B [hyp];
  divstep (d,f,g) = d',f',g' [part] by MESON_TAC, hyp;
  --B < f [part2] by MESON_TAC, hyp;
  f < B [part3] by MESON_TAC, hyp;
  --B < g [part4] by MESON_TAC, hyp;
  g < B [part5] by MESON_TAC, hyp;
  (if d > &0 /\ g rem &2 = &1
   then &1 - d,g,(g - f) div &2
   else &1 + d,f,(g + g rem &2 * f) div &2) =
  d',f',g'
  ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B [sufficient]
  proof
    cases;
    suppose d > &0 /\ g rem &2 = &1 [case_hyp];
      --B < g /\ g < B /\ --B < (g - f) div &2 /\ (g - f) div &2 < B [sufficient3] by (ASM_SIMP_TAC
        [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH `&0:int < &2`] THEN ASM_INT_ARITH_TAC), part2, part3, part4, part5, case_hyp;
      &1 - d = d' /\ g = f' /\ (g - f) div &2 = g'
      ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B [sufficient2] by DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM)), part2, part3, part4, part5, case_hyp, sufficient3;
      &1 - d,g,(g - f) div &2 = d',f',g'
      ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B [reduced] by REWRITE_TAC [PAIR_EQ], sufficient2;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(d > &0 /\ g rem &2 = &1) [case_hyp2];
      &2 * (--B + &1) <= g + &0 * f /\ g + &0 * f < &2 * B [first] by ASM_INT_ARITH_TAC, part4, part5;
      &2 * (--B + &1) <= g + &1 * f /\ g + &1 * f < &2 * B [second] by ASM_INT_ARITH_TAC, part2, part3, part4, part5;
      &2 * (--B + &1) <= g + g rem &2 * f /\ g + g rem &2 * f < &2 * B [sufficient6] by DISJ_CASES_THEN SUBST1_TAC (SPEC `g:int` INT_REM_2_CASES), part2, part3, part4, part5, case_hyp2, first, second;
      --B < f /\
      f < B /\
      --B < (g + g rem &2 * f) div &2 /\
      (g + g rem &2 * f) div &2 < B [sufficient5] by ASM_SIMP_TAC
        [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH `&0:int < &2`], part2, part3, part4, part5, case_hyp2, sufficient6;
      &1 + d = d' /\ f = f' /\ (g + g rem &2 * f) div &2 = g'
      ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B [sufficient4] by DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ((o) SUBST1_TAC SYM)), part2, part3, part4, part5, case_hyp2, sufficient5;
      &1 + d,f,(g + g rem &2 * f) div &2 = d',f',g'
      ==> --B < f' /\ f' < B /\ --B < g' /\ g' < B [reduced2] by REWRITE_TAC [PAIR_EQ], sufficient4;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [divstep])), part, part2, part3, part4, part5, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extend invariant lemmas to n-fold iteration of divstep.                   *)
(* ------------------------------------------------------------------------- *)

let ITER_DIVSTEP_ODD = Miz3_inline.prove
 (`!n d f g d' f' g'.
        f rem &2 = &1 /\
        ITER n divstep (d,f,g) = d',f',g'
        ==> f' rem &2 = &1`,
  ("@binding:Divstep/divstep.ml:135:4:ITER_DIVSTEP_ODD:0", {miz|!(n:num) (d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
    (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
    (n:num)
    (divstep:real#int#int->real#int#int)
    ((d:real),(f:int),(g:int)) =
    (d':real),(f':int),(g':int)
    ==> (f':int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [1]
proof
  !(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
      (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
      (d:real) = (d':real) /\
      (f:int) = (f':int) /\
      (g:int) = (g':int)
      ==> (f':int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [2]
    by MESON_TAC [];
  !(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
      (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
      (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
      0
      (divstep:real#int#int->real#int#int)
      ((d:real),(f:int),(g:int)) =
      (d':real),(f':int),(g':int)
      ==> (f':int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [ITER_ALT; PAIR_EQ]),2;
  !(n:num).
      (!(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
           (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
           (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
           (n:num)
           (divstep:real#int#int->real#int#int)
           ((d:real),(f:int),(g:int)) =
           (d':real),(f':int),(g':int)
           ==> (f':int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1)
      ==> (!(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
               (f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1 /\
               (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
               ((SUC:num->num) (n:num))
               (divstep:real#int#int->real#int#int)
               ((d:real),(f:int),(g:int)) =
               (d':real),(f':int),(g':int)
               ==> (f':int) rem (int_of_num:num->int)2 =
                   (int_of_num:num->int)1) [4]
  proof
    let n be num;
    assume !(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
               (f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1 /\
               (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
               (n:num)
               (divstep:real#int#int->real#int#int)
               ((d:real),(f:int),(g:int)) =
               (d':real),(f':int),(g':int)
               ==> (f':int) rem (int_of_num:num->int)2 =
                   (int_of_num:num->int)1 [5];
    !(d:real) (d':real) (g:int) (g':int) (f:int) (f':int).
        (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
        (n:num)
        (divstep:real#int#int->real#int#int)
        ((divstep:real#int#int->real#int#int)
        ((d:real),(f:int),(g:int))) =
        (d':real),(f':int),(g':int)
        ==> (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
        ==> (f':int) rem (int_of_num:num->int)2 =
            (int_of_num:num->int)1 [6]
    proof
      let d d' be real;
      let g g' f f' be int;
      assume (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
             (n:num)
             (divstep:real#int#int->real#int#int)
             ((divstep:real#int#int->real#int#int)
             ((d:real),(f:int),(g:int))) =
             (d':real),(f':int),(g':int) [7];
      assume (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 [8];
      ?(d:real) (f:int) (g:int) (d':real) (g':int).
          (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
          (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
          (n:num)
          (divstep:real#int#int->real#int#int)
          ((d:real),(f:int),(g:int)) =
          (d':real),(f':int),(g':int) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_METIS_TAC [DIVSTEP_STAYS_ODD; PAIR]),8,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,8,7,9;
    !(d:real) (f:int) (g:int) (d':real) (f':int) (g':int).
        (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1 /\
        (ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
        (n:num)
        (divstep:real#int#int->real#int#int)
        ((divstep:real#int#int->real#int#int)
        ((d:real),(f:int),(g:int))) =
        (d':real),(f':int),(g':int)
        ==> (f':int) rem (int_of_num:num->int)2 =
            (int_of_num:num->int)1 [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ITER_ALT; PAIR_EQ]),5,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let ITER_DIVSTEP_ZERO = Miz3_inline.prove
 (`!n d f g d' f' g'.
        g = &0 /\
        ITER n divstep (d,f,g) = d',f',g'
        ==> g' = &0`,
  ("@binding:Divstep/divstep.ml:144:4:ITER_DIVSTEP_ZERO:0", {miz|forall n d f g d' f' g'.
    g = &0 /\ ITER n divstep (d,f,g) = d',f',g' ==> g' = &0
proof
  forall d f g d' f' g'.
      g = &0 /\ ITER 0 divstep (d,f,g) = d',f',g' ==> g' = &0 [base] by (REWRITE_TAC [ITER_ALT; PAIR_EQ] THEN MESON_TAC []);
  now [step]
    let n be num;
    assume forall d f g d' f' g'.
        g = &0 /\ ITER n divstep (d,f,g) = d',f',g' ==> g' = &0 [hyp];
    thus forall d f g d' f' g'.
        g = &0 /\ ITER (SUC n) divstep (d,f,g) = d',f',g' ==> g' = &0
    proof
      forall d f g d' f' g'.
          g = &0 /\ ITER n divstep (divstep (d,f,g)) = d',f',g' ==> g' = &0 [sufficient]
      proof
        let d be real;
        let f g be int;
        let d' be real;
        let f' g' be int;
        assume g = &0 /\ ITER n divstep (divstep (d,f,g)) = d',f',g' [hyp2];
        exists d f g d' f'. g = &0 /\ ITER n divstep (d,f,g) = d',f',g' [sufficient2] by ASM_METIS_TAC [DIVSTEP_STAYS_ZERO; PAIR], hyp2;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient2;
    qed by REWRITE_TAC [ITER_ALT; PAIR_EQ], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let ITER_DIVSTEP_GCD = Miz3_inline.prove
 (`!n d f g d' f' g'.
        f rem &2 = &1 /\
        ITER n divstep (d,f,g) = d',f',g'
        ==> gcd(f',g') = gcd(f,g)`,
  ("@binding:Divstep/divstep.ml:153:4:ITER_DIVSTEP_GCD:0", {miz|forall n d f g d' f' g'.
    f rem &2 = &1 /\ ITER n divstep (d,f,g) = d',f',g'
    ==> gcd (f',g') = gcd (f,g)
proof
  forall d f g d' f' g'.
      f rem &2 = &1 /\ ITER 0 divstep (d,f,g) = d',f',g'
      ==> gcd (f',g') = gcd (f,g) [base] by ASM_SIMP_TAC [ITER_ALT; PAIR_EQ];
  now [step]
    let n be num;
    assume forall d f g d' f' g'.
        f rem &2 = &1 /\ ITER n divstep (d,f,g) = d',f',g'
        ==> gcd (f',g') = gcd (f,g) [hyp];
    thus forall d f g d' f' g'.
        f rem &2 = &1 /\ ITER (SUC n) divstep (d,f,g) = d',f',g'
        ==> gcd (f',g') = gcd (f,g) by (ASM_SIMP_TAC [ITER_ALT; PAIR_EQ] THEN ASM_METIS_TAC [DIVSTEP_STAYS_ODD; DIVSTEP_MAINTAINS_GCD; PAIR]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So we can express termination with g = 0 in two equivalent ways.          *)
(* ------------------------------------------------------------------------- *)

let ITER_DIVSTEP_BOUND_ALT = Miz3_inline.prove
 (`!t m. (?n. n <= m /\ SND(SND(ITER n divstep t)) = &0) <=>
         SND(SND(ITER m divstep t)) = &0`,
  ("@binding:Divstep/divstep.ml:165:4:ITER_DIVSTEP_BOUND_ALT:0", {miz|forall t m.
    (exists n. n <= m /\ SND (SND (ITER n divstep t)) = &0) <=>
    SND (SND (ITER m divstep t)) = &0
proof
  let t be real#int#int;
  let m be num;
  (exists n. n <= m /\ SND (SND (ITER n divstep t)) = &0)
  ==> SND (SND (ITER m divstep t)) = &0 [forward]
  proof
    forall n d.
        m = n + d /\ SND (SND (ITER n divstep t)) = &0
        ==> SND (SND (ITER d divstep (ITER n divstep t))) = &0 [sufficient2]
    proof
      let n d be num;
      forall q. SND (SND q) = &0 ==> SND (SND (ITER d divstep q)) = &0 [sufficient4] by (REWRITE_TAC [FORALL_PAIR_THM] THEN MESON_TAC [ITER_DIVSTEP_ZERO; PAIR]);
      SND (SND (ITER n divstep t)) = &0
      ==> SND (SND (ITER d divstep (ITER n divstep t))) = &0 [sufficient3] by SPEC_TAC (`ITER n divstep t`, `q:real#int#int`), sufficient4;
    qed by DISCH_THEN ((o) MP_TAC CONJUNCT2), sufficient3;
    forall n d.
        m = n + d /\ SND (SND (ITER n divstep t)) = &0
        ==> SND (SND (ITER m divstep t)) = &0 [sufficient] by SIMP_TAC [ONCE_REWRITE_RULE [ADD_SYM] (GSYM ITER_ADD)], sufficient2;
  qed by REWRITE_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM], sufficient;
  SND (SND (ITER m divstep t)) = &0
  ==> (exists n. n <= m /\ SND (SND (ITER n divstep t)) = &0) [backward] by MESON_TAC [LE_REFL];
qed by EQ_TAC, forward, backward;
|miz}));;

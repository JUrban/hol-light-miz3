(* ========================================================================= *)
(* Arithmetization of syntax and Tarski's theorem.                           *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* This is to fake the fact that we might really be using strings.           *)
(* ------------------------------------------------------------------------- *)

let number = new_definition
 `number(x) = 2 * (x DIV 2) + (1 - x MOD 2)`;;

let denumber = new_definition
 `denumber = number`;;

let NUMBER_DENUMBER = Miz3_inline.prove
 (`(!s. denumber(number s) = s) /\
   (!n. number(denumber n) = n)`,
  ("@binding:Arithmetic/tarski.ml:17:4:NUMBER_DENUMBER:0", {miz|(!(s:num). (denumber:num->num) ((number:num->num) (s:num)) = (s:num)) /\
(!(n:num). (number:num->num) ((denumber:num->num) (n:num)) = (n:num)) [1]
proof
  !(s:num).
      (2 * (s:num) DIV 2 + 1 - (s:num) MOD 2) DIV 2 * 2 +
      1 - ((s:num) DIV 2 * 2 + 1 - (s:num) MOD 2) MOD 2 =
      (s:num) [2] by SIMP_TAC
  [ARITH_RULE (parse_term "x < 2 ==> (2 * y + x) DIV 2 = y");
  MOD_MULT_ADD;
  MOD_LT;
  GSYM DIVISION;
  ARITH_EQ;
  ARITH_RULE (parse_term "1 - m < 2");
  ARITH_RULE (parse_term "x < 2 ==> 1 - (1 - x) = x")];
  !(s:num).
      2 * (2 * (s:num) DIV 2 + 1 - (s:num) MOD 2) DIV 2 +
      1 - (2 * (s:num) DIV 2 + 1 - (s:num) MOD 2) MOD 2 =
      (s:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [number; denumber]),3;
|miz}));;

let NUMBER_INJ = Miz3_inline.prove
 (`!x y. number(x) = number(y) <=> x = y`,
  ("@binding:Arithmetic/tarski.ml:25:4:NUMBER_INJ:0", {miz|!(x:num) (y:num).
    ((number:num->num) (x:num) = (number:num->num) (y:num)) =
    (x:num) =
    (y:num) [1] by MESON_TAC [NUMBER_DENUMBER];
|miz}));;

let NUMBER_SURJ = Miz3_inline.prove
 (`!y. ?x. number(x) = y`,
  ("@binding:Arithmetic/tarski.ml:29:4:NUMBER_SURJ:0", {miz|!(y:num). ?(x:num). (number:num->num) (x:num) = (y:num) [1] by MESON_TAC [NUMBER_DENUMBER];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arithmetization.                                                          *)
(* ------------------------------------------------------------------------- *)

let gterm = new_recursive_definition term_RECURSION
  `(gterm (V x) = NPAIR 0 (number x)) /\
   (gterm Z = NPAIR 1 0) /\
   (gterm (Suc t) = NPAIR 2 (gterm t)) /\
   (gterm (s ++ t) = NPAIR 3 (NPAIR (gterm s) (gterm t))) /\
   (gterm (s ** t) = NPAIR 4 (NPAIR (gterm s) (gterm t)))`;;

let gform = new_recursive_definition form_RECURSION
  `(gform False = NPAIR 0 0) /\
   (gform True = NPAIR 0 1) /\
   (gform (s === t) = NPAIR 1 (NPAIR (gterm s) (gterm t))) /\
   (gform (s << t) = NPAIR 2 (NPAIR (gterm s) (gterm t))) /\
   (gform (s <<= t) = NPAIR 3 (NPAIR (gterm s) (gterm t))) /\
   (gform (Not p) = NPAIR 4 (gform p)) /\
   (gform (p && q) = NPAIR 5 (NPAIR (gform p) (gform q))) /\
   (gform (p || q) = NPAIR 6 (NPAIR (gform p) (gform q))) /\
   (gform (p --> q) = NPAIR 7 (NPAIR (gform p) (gform q))) /\
   (gform (p <-> q) = NPAIR 8 (NPAIR (gform p) (gform q))) /\
   (gform (!! x p) = NPAIR 9 (NPAIR (number x) (gform p))) /\
   (gform (?? x p) = NPAIR 10 (NPAIR (number x) (gform p)))`;;

(* ------------------------------------------------------------------------- *)
(* Injectivity.                                                              *)
(* ------------------------------------------------------------------------- *)

let GTERM_INJ = Miz3_inline.prove
 (`!s t. (gterm s = gterm t) <=> (s = t)`,
  ("@binding:Arithmetic/tarski.ml:62:4:GTERM_INJ:0", {miz|!(s:term) (t:term).
    ((gterm:term->num) (s:term) = (gterm:term->num) (t:term)) =
    (s:term) =
    (t:term) [1]
proof
  ((gterm:term->num) (Z:term) = (gterm:term->num) (Z:term)) =
  (Z:term) =
  (Z:term) /\
  (!(a:num).
       ((gterm:term->num) (Z:term) =
        (gterm:term->num) ((V:num->term) (a:num))) =
       (Z:term) =
       (V:num->term) (a:num)) /\
  (!(a:term).
       ((gterm:term->num) (Z:term) = (gterm:term->num) (a:term)) =
       (Z:term) =
       (a:term)
       ==> ((gterm:term->num) (Z:term) =
            (gterm:term->num) ((Suc:term->term) (a:term))) =
           (Z:term) =
           (Suc:term->term) (a:term)) /\
  (!(a0:term) (a1:term).
       ((gterm:term->num) (Z:term) = (gterm:term->num) (a0:term)) =
       (Z:term) =
       (a0:term) /\
       ((gterm:term->num) (Z:term) = (gterm:term->num) (a1:term)) =
       (Z:term) =
       (a1:term)
       ==> ((gterm:term->num) (Z:term) =
            (gterm:term->num) ((a0:term) ++ (a1:term))) =
           (Z:term) =
           (a0:term) ++ (a1:term)) /\
  (!(a0:term) (a1:term).
       ((gterm:term->num) (Z:term) = (gterm:term->num) (a0:term)) =
       (Z:term) =
       (a0:term) /\
       ((gterm:term->num) (Z:term) = (gterm:term->num) (a1:term)) =
       (Z:term) =
       (a1:term)
       ==> ((gterm:term->num) (Z:term) =
            (gterm:term->num) ((a0:term) ** (a1:term))) =
           (Z:term) =
           (a0:term) ** (a1:term)) [2] by ASM_REWRITE_TAC
  [term_DISTINCT; term_INJ; gterm; NPAIR_INJ; NUMBER_INJ; ARITH_EQ];
  !(t:term).
      ((gterm:term->num) (Z:term) = (gterm:term->num) (t:term)) =
      (Z:term) =
      (t:term) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),2;
  !(a:num) (t:term).
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (gterm:term->num) (t:term)) =
      (V:num->term) (a:num) =
      (t:term) [4]
  proof
    let a be num;
    ((gterm:term->num) ((V:num->term) (a:num)) =
     (gterm:term->num) (Z:term)) =
    (V:num->term) (a:num) =
    (Z:term) /\
    (!(a':num).
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) ((V:num->term) (a':num))) =
         (V:num->term) (a:num) =
         (V:num->term) (a':num)) /\
    (!(a':term).
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) (a':term)) =
         (V:num->term) (a:num) =
         (a':term)
         ==> ((gterm:term->num) ((V:num->term) (a:num)) =
              (gterm:term->num) ((Suc:term->term) (a':term))) =
             (V:num->term) (a:num) =
             (Suc:term->term) (a':term)) /\
    (!(a0:term) (a1:term).
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) (a0:term)) =
         (V:num->term) (a:num) =
         (a0:term) /\
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) (a1:term)) =
         (V:num->term) (a:num) =
         (a1:term)
         ==> ((gterm:term->num) ((V:num->term) (a:num)) =
              (gterm:term->num) ((a0:term) ++ (a1:term))) =
             (V:num->term) (a:num) =
             (a0:term) ++ (a1:term)) /\
    (!(a0:term) (a1:term).
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) (a0:term)) =
         (V:num->term) (a:num) =
         (a0:term) /\
         ((gterm:term->num) ((V:num->term) (a:num)) =
          (gterm:term->num) (a1:term)) =
         (V:num->term) (a:num) =
         (a1:term)
         ==> ((gterm:term->num) ((V:num->term) (a:num)) =
              (gterm:term->num) ((a0:term) ** (a1:term))) =
             (V:num->term) (a:num) =
             (a0:term) ** (a1:term)) [5] from ASM_REWRITE_TAC
  [term_DISTINCT; term_INJ; gterm; NPAIR_INJ; NUMBER_INJ; ARITH_EQ];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),5;
  !(a:term).
      (!(t:term).
           ((gterm:term->num) (a:term) = (gterm:term->num) (t:term)) =
           (a:term) =
           (t:term))
      ==> (!(t:term).
               ((gterm:term->num) ((Suc:term->term) (a:term)) =
                (gterm:term->num) (t:term)) =
               (Suc:term->term) (a:term) =
               (t:term)) [6]
  proof
    let a be term;
    (!(t:term).
         ((gterm:term->num) (a:term) = (gterm:term->num) (t:term)) =
         (a:term) =
         (t:term))
    ==> (!(t:term).
             ((gterm:term->num) ((Suc:term->term) (a:term)) =
              (gterm:term->num) (t:term)) =
             (Suc:term->term) (a:term) =
             (t:term)) [7]
    proof
      assume !(t:term).
                 ((gterm:term->num) (a:term) =
                  (gterm:term->num) (t:term)) =
                 (a:term) =
                 (t:term) [8];
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (gterm:term->num) (Z:term)) =
      (Suc:term->term) (a:term) =
      (Z:term) /\
      (!(a':num).
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) ((V:num->term) (a':num))) =
           (Suc:term->term) (a:term) =
           (V:num->term) (a':num)) /\
      (!(a':term).
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) (a':term)) =
           (Suc:term->term) (a:term) =
           (a':term)
           ==> ((gterm:term->num) ((Suc:term->term) (a:term)) =
                (gterm:term->num) ((Suc:term->term) (a':term))) =
               (Suc:term->term) (a:term) =
               (Suc:term->term) (a':term)) /\
      (!(a0:term) (a1:term).
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) (a0:term)) =
           (Suc:term->term) (a:term) =
           (a0:term) /\
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) (a1:term)) =
           (Suc:term->term) (a:term) =
           (a1:term)
           ==> ((gterm:term->num) ((Suc:term->term) (a:term)) =
                (gterm:term->num) ((a0:term) ++ (a1:term))) =
               (Suc:term->term) (a:term) =
               (a0:term) ++ (a1:term)) /\
      (!(a0:term) (a1:term).
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) (a0:term)) =
           (Suc:term->term) (a:term) =
           (a0:term) /\
           ((gterm:term->num) ((Suc:term->term) (a:term)) =
            (gterm:term->num) (a1:term)) =
           (Suc:term->term) (a:term) =
           (a1:term)
           ==> ((gterm:term->num) ((Suc:term->term) (a:term)) =
                (gterm:term->num) ((a0:term) ** (a1:term))) =
               (Suc:term->term) (a:term) =
               (a0:term) ** (a1:term)) [9] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [term_DISTINCT; term_INJ; gterm; NPAIR_INJ; NUMBER_INJ; ARITH_EQ]),8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
  !(a0:term) (a1:term).
      (!(t:term).
           ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
           (a0:term) =
           (t:term)) /\
      (!(t:term).
           ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
           (a1:term) =
           (t:term))
      ==> (!(t:term).
               ((gterm:term->num) ((a0:term) ++ (a1:term)) =
                (gterm:term->num) (t:term)) =
               (a0:term) ++ (a1:term) =
               (t:term)) [10]
  proof
    let a0 a1 be term;
    (!(t:term).
         ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
         (a1:term) =
         (t:term))
    ==> (!(t:term).
             ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
             (a0:term) =
             (t:term))
    ==> (!(t:term).
             ((gterm:term->num) ((a0:term) ++ (a1:term)) =
              (gterm:term->num) (t:term)) =
             (a0:term) ++ (a1:term) =
             (t:term)) [11]
    proof
      assume !(t:term).
                 ((gterm:term->num) (a1:term) =
                  (gterm:term->num) (t:term)) =
                 (a1:term) =
                 (t:term) [12];
      assume !(t:term).
                 ((gterm:term->num) (a0:term) =
                  (gterm:term->num) (t:term)) =
                 (a0:term) =
                 (t:term) [13];
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (gterm:term->num) (Z:term)) =
      (a0:term) ++ (a1:term) =
      (Z:term) /\
      (!(a:num).
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) ((V:num->term) (a:num))) =
           (a0:term) ++ (a1:term) =
           (V:num->term) (a:num)) /\
      (!(a:term).
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) (a:term)) =
           (a0:term) ++ (a1:term) =
           (a:term)
           ==> ((gterm:term->num) ((a0:term) ++ (a1:term)) =
                (gterm:term->num) ((Suc:term->term) (a:term))) =
               (a0:term) ++ (a1:term) =
               (Suc:term->term) (a:term)) /\
      (!(a0':term) (a1':term).
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) (a0':term)) =
           (a0:term) ++ (a1:term) =
           (a0':term) /\
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) (a1':term)) =
           (a0:term) ++ (a1:term) =
           (a1':term)
           ==> ((gterm:term->num) ((a0:term) ++ (a1:term)) =
                (gterm:term->num) ((a0':term) ++ (a1':term))) =
               (a0:term) ++ (a1:term) =
               (a0':term) ++ (a1':term)) /\
      (!(a0':term) (a1':term).
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) (a0':term)) =
           (a0:term) ++ (a1:term) =
           (a0':term) /\
           ((gterm:term->num) ((a0:term) ++ (a1:term)) =
            (gterm:term->num) (a1':term)) =
           (a0:term) ++ (a1:term) =
           (a1':term)
           ==> ((gterm:term->num) ((a0:term) ++ (a1:term)) =
                (gterm:term->num) ((a0':term) ** (a1':term))) =
               (a0:term) ++ (a1:term) =
               (a0':term) ** (a1':term)) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [term_DISTINCT; term_INJ; gterm; NPAIR_INJ; NUMBER_INJ; ARITH_EQ]),13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC term_INDUCT),13,12,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  !(a0:term) (a1:term).
      (!(t:term).
           ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
           (a0:term) =
           (t:term)) /\
      (!(t:term).
           ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
           (a1:term) =
           (t:term))
      ==> (!(t:term).
               ((gterm:term->num) ((a0:term) ** (a1:term)) =
                (gterm:term->num) (t:term)) =
               (a0:term) ** (a1:term) =
               (t:term)) [15]
  proof
    let a0 a1 be term;
    (!(t:term).
         ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
         (a1:term) =
         (t:term))
    ==> (!(t:term).
             ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
             (a0:term) =
             (t:term))
    ==> (!(t:term).
             ((gterm:term->num) ((a0:term) ** (a1:term)) =
              (gterm:term->num) (t:term)) =
             (a0:term) ** (a1:term) =
             (t:term)) [16]
    proof
      assume !(t:term).
                 ((gterm:term->num) (a1:term) =
                  (gterm:term->num) (t:term)) =
                 (a1:term) =
                 (t:term) [17];
      assume !(t:term).
                 ((gterm:term->num) (a0:term) =
                  (gterm:term->num) (t:term)) =
                 (a0:term) =
                 (t:term) [18];
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (gterm:term->num) (Z:term)) =
      (a0:term) ** (a1:term) =
      (Z:term) /\
      (!(a:num).
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) ((V:num->term) (a:num))) =
           (a0:term) ** (a1:term) =
           (V:num->term) (a:num)) /\
      (!(a:term).
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) (a:term)) =
           (a0:term) ** (a1:term) =
           (a:term)
           ==> ((gterm:term->num) ((a0:term) ** (a1:term)) =
                (gterm:term->num) ((Suc:term->term) (a:term))) =
               (a0:term) ** (a1:term) =
               (Suc:term->term) (a:term)) /\
      (!(a0':term) (a1':term).
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) (a0':term)) =
           (a0:term) ** (a1:term) =
           (a0':term) /\
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) (a1':term)) =
           (a0:term) ** (a1:term) =
           (a1':term)
           ==> ((gterm:term->num) ((a0:term) ** (a1:term)) =
                (gterm:term->num) ((a0':term) ++ (a1':term))) =
               (a0:term) ** (a1:term) =
               (a0':term) ++ (a1':term)) /\
      (!(a0':term) (a1':term).
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) (a0':term)) =
           (a0:term) ** (a1:term) =
           (a0':term) /\
           ((gterm:term->num) ((a0:term) ** (a1:term)) =
            (gterm:term->num) (a1':term)) =
           (a0:term) ** (a1:term) =
           (a1':term)
           ==> ((gterm:term->num) ((a0:term) ** (a1:term)) =
                (gterm:term->num) ((a0':term) ** (a1':term))) =
               (a0:term) ** (a1:term) =
               (a0':term) ** (a1':term)) [19]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [term_DISTINCT; term_INJ; gterm; NPAIR_INJ; NUMBER_INJ; ARITH_EQ]),18,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC term_INDUCT),18,17,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),16;
  (!(t:term).
       ((gterm:term->num) (Z:term) = (gterm:term->num) (t:term)) =
       (Z:term) =
       (t:term)) /\
  (!(a:num) (t:term).
       ((gterm:term->num) ((V:num->term) (a:num)) =
        (gterm:term->num) (t:term)) =
       (V:num->term) (a:num) =
       (t:term)) /\
  (!(a:term).
       (!(t:term).
            ((gterm:term->num) (a:term) = (gterm:term->num) (t:term)) =
            (a:term) =
            (t:term))
       ==> (!(t:term).
                ((gterm:term->num) ((Suc:term->term) (a:term)) =
                 (gterm:term->num) (t:term)) =
                (Suc:term->term) (a:term) =
                (t:term))) /\
  (!(a0:term) (a1:term).
       (!(t:term).
            ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
            (a0:term) =
            (t:term)) /\
       (!(t:term).
            ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
            (a1:term) =
            (t:term))
       ==> (!(t:term).
                ((gterm:term->num) ((a0:term) ++ (a1:term)) =
                 (gterm:term->num) (t:term)) =
                (a0:term) ++ (a1:term) =
                (t:term))) /\
  (!(a0:term) (a1:term).
       (!(t:term).
            ((gterm:term->num) (a0:term) = (gterm:term->num) (t:term)) =
            (a0:term) =
            (t:term)) /\
       (!(t:term).
            ((gterm:term->num) (a1:term) = (gterm:term->num) (t:term)) =
            (a1:term) =
            (t:term))
       ==> (!(t:term).
                ((gterm:term->num) ((a0:term) ** (a1:term)) =
                 (gterm:term->num) (t:term)) =
                (a0:term) ** (a1:term) =
                (t:term))) [20]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),3,4,6,10,15;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),20;
|miz}));;

let GFORM_INJ = Miz3_inline.prove
 (`!p q. (gform p = gform q) <=> (p = q)`,
  ("@binding:Arithmetic/tarski.ml:74:4:GFORM_INJ:0", {miz|!(p:form) (q:form).
    ((gform:form->num) (p:form) = (gform:form->num) (q:form)) =
    (p:form) =
    (q:form) [1]
proof
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool) ((gform :form->num) (False :form)))
       ((gform :form->num) (False :form))))
     ((((=) :form->form->bool) (False :form)) (False :form))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool) ((gform :form->num) (False :form)))
        ((gform :form->num) (True :form))))
      ((((=) :form->form->bool) (False :form)) (True :form))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (False :form)))
             ((gform :form->num)
              ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
           ((((=) :form->form->bool) (False :form))
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num) (False :form)))
              ((gform :form->num)
               ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
            ((((=) :form->form->bool) (False :form))
             ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (False :form)))
               ((gform :form->num)
                ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))
             ((((=) :form->form->bool) (False :form))
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (False :form)))
                ((gform :form->num) (a :form))))
              ((((=) :form->form->bool) (False :form)) (a :form))))
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (False :form)))
               ((gform :form->num) ((Not :form->form) (a :form)))))
             ((((=) :form->form->bool) (False :form))
              ((Not :form->form) (a :form))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (False :form)))
                     ((gform :form->num) (a0 :form))))
                   ((((=) :form->form->bool) (False :form)) (a0 :form))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (False :form)))
                    ((gform :form->num) (a1 :form))))
                  ((((=) :form->form->bool) (False :form)) (a1 :form)))))
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (False :form)))
                  ((gform :form->num)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))
                ((((=) :form->form->bool) (False :form))
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (False :form)))
                      ((gform :form->num) (a0 :form))))
                    ((((=) :form->form->bool) (False :form))
                     (a0 :form))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (False :form)))
                     ((gform :form->num) (a1 :form))))
                   ((((=) :form->form->bool) (False :form)) (a1 :form)))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (False :form)))
                   ((gform :form->num)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form)))))
                 ((((=) :form->form->bool) (False :form))
                  ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (False :form)))
                       ((gform :form->num) (a0 :form))))
                     ((((=) :form->form->bool) (False :form))
                      (a0 :form))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (False :form)))
                      ((gform :form->num) (a1 :form))))
                    ((((=) :form->form->bool) (False :form))
                     (a1 :form)))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (False :form)))
                    ((gform :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form)))))
                  ((((=) :form->form->bool) (False :form))
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (False :form)))
                        ((gform :form->num) (a0 :form))))
                      ((((=) :form->form->bool) (False :form))
                       (a0 :form))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (False :form)))
                       ((gform :form->num) (a1 :form))))
                     ((((=) :form->form->bool) (False :form))
                      (a1 :form)))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (False :form)))
                     ((gform :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form)))))
                   ((((=) :form->form->bool) (False :form))
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (False :form)))
                       ((gform :form->num) (a1 :form))))
                     ((((=) :form->form->bool) (False :form))
                      (a1 :form))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (False :form)))
                      ((gform :form->num)
                       (((!! :num->form->form) (a0 :num)) (a1 :form)))))
                    ((((=) :form->form->bool) (False :form))
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (False :form)))
                      ((gform :form->num) (a1 :form))))
                    ((((=) :form->form->bool) (False :form))
                     (a1 :form))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (False :form)))
                     ((gform :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form)))))
                   ((((=) :form->form->bool) (False :form))
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [2]
    by ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ];
  !(q:form).
      ((gform:form->num) (False:form) = (gform:form->num) (q:form)) =
      (False:form) =
      (q:form) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),2;
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool) ((gform :form->num) (True :form)))
       ((gform :form->num) (False :form))))
     ((((=) :form->form->bool) (True :form)) (False :form))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool) ((gform :form->num) (True :form)))
        ((gform :form->num) (True :form))))
      ((((=) :form->form->bool) (True :form)) (True :form))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (True :form)))
             ((gform :form->num)
              ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
           ((((=) :form->form->bool) (True :form))
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (True :form)))
              ((gform :form->num)
               ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
            ((((=) :form->form->bool) (True :form))
             ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (True :form)))
               ((gform :form->num)
                ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))
             ((((=) :form->form->bool) (True :form))
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (True :form)))
                ((gform :form->num) (a :form))))
              ((((=) :form->form->bool) (True :form)) (a :form))))
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (True :form)))
               ((gform :form->num) ((Not :form->form) (a :form)))))
             ((((=) :form->form->bool) (True :form))
              ((Not :form->form) (a :form))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (True :form)))
                     ((gform :form->num) (a0 :form))))
                   ((((=) :form->form->bool) (True :form)) (a0 :form))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (True :form)))
                    ((gform :form->num) (a1 :form))))
                  ((((=) :form->form->bool) (True :form)) (a1 :form)))))
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (True :form)))
                  ((gform :form->num)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))
                ((((=) :form->form->bool) (True :form))
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (True :form)))
                      ((gform :form->num) (a0 :form))))
                    ((((=) :form->form->bool) (True :form)) (a0 :form))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (True :form)))
                     ((gform :form->num) (a1 :form))))
                   ((((=) :form->form->bool) (True :form)) (a1 :form)))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (True :form)))
                   ((gform :form->num)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form)))))
                 ((((=) :form->form->bool) (True :form))
                  ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (True :form)))
                       ((gform :form->num) (a0 :form))))
                     ((((=) :form->form->bool) (True :form))
                      (a0 :form))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (True :form)))
                      ((gform :form->num) (a1 :form))))
                    ((((=) :form->form->bool) (True :form)) (a1 :form)))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (True :form)))
                    ((gform :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form)))))
                  ((((=) :form->form->bool) (True :form))
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (True :form)))
                        ((gform :form->num) (a0 :form))))
                      ((((=) :form->form->bool) (True :form))
                       (a0 :form))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (True :form)))
                       ((gform :form->num) (a1 :form))))
                     ((((=) :form->form->bool) (True :form))
                      (a1 :form)))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (True :form)))
                     ((gform :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form)))))
                   ((((=) :form->form->bool) (True :form))
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (True :form)))
                       ((gform :form->num) (a1 :form))))
                     ((((=) :form->form->bool) (True :form))
                      (a1 :form))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (True :form)))
                      ((gform :form->num)
                       (((!! :num->form->form) (a0 :num)) (a1 :form)))))
                    ((((=) :form->form->bool) (True :form))
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (True :form)))
                      ((gform :form->num) (a1 :form))))
                    ((((=) :form->form->bool) (True :form)) (a1 :form))))
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (True :form)))
                     ((gform :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form)))))
                   ((((=) :form->form->bool) (True :form))
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [4]
    from ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ];
  !(q:form).
      ((gform:form->num) (True:form) = (gform:form->num) (q:form)) =
      (True:form) =
      (q:form) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),4;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((===) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((===) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))))) [6]
  proof
    let a0 be term;
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((===) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((===) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))) [7]
    proof
      let a1 be term;
      !(a0':term) (a1':term).
          ((gterm:term->num) (a0:term) = (gterm:term->num) (a0':term) /\
           (gterm:term->num) (a1:term) = (gterm:term->num) (a1':term)) =
          ((a0:term) = (a0':term) /\ (a1:term) = (a1':term)) [8]
        from REWRITE_TAC [GTERM_INJ; NUMBER_INJ];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((===) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((===) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((===) :term->term->form) (a0 :term)) (a1 :term))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((===) :term->term->form) (a0 :term))
                      (a1 :term))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((===) :term->term->form) (a0 :term))
                      (a1 :term))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((===) :term->term->form) (a0 :term))
                         (a1 :term))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((===) :term->term->form) (a0 :term))
                         (a1 :term))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((===) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((===) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((===) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((===) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((===) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((===) :term->term->form) (a0 :term))
                               (a1 :term))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((===) :term->term->form) (a0 :term))
                             (a1 :term))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((===) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((===) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((===) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((===) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((===) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [9]
        by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),8;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),7;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))))) [10]
  proof
    let a0 be term;
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))) [11]
    proof
      let a1 be term;
      !(a0':term) (a1':term).
          ((gterm:term->num) (a0:term) = (gterm:term->num) (a0':term) /\
           (gterm:term->num) (a1:term) = (gterm:term->num) (a1':term)) =
          ((a0:term) = (a0':term) /\ (a1:term) = (a1':term)) [12]
        from REWRITE_TAC [GTERM_INJ; NUMBER_INJ];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<) :term->term->form) (a0 :term))
                       (a1 :term)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((<<) :term->term->form) (a0 :term))
                       (a1 :term)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((<<) :term->term->form) (a0 :term))
                               (a1 :term))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((<<) :term->term->form) (a0 :term))
                             (a1 :term))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [13]
        by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),12;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),13;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),11;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))))) [14]
  proof
    let a0 be term;
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
          (q :form))))))) [15]
    proof
      let a1 be term;
      !(a0':term) (a1':term).
          ((gterm:term->num) (a0:term) = (gterm:term->num) (a0':term) /\
           (gterm:term->num) (a1:term) = (gterm:term->num) (a1':term)) =
          ((a0:term) = (a0':term) /\ (a1:term) = (a1':term)) [16]
        from REWRITE_TAC [GTERM_INJ; NUMBER_INJ];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<=) :term->term->form) (a0 :term))
                      (a1 :term))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<=) :term->term->form) (a0 :term))
                      (a1 :term))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<=) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((<<=) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<=) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<=) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((<<=) :term->term->form) (a0 :term))
                               (a1 :term))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((<<=) :term->term->form) (a0 :term))
                             (a1 :term))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<=) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<<=) :term->term->form) (a0 :term))
                              (a1 :term))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<=) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<<=) :term->term->form) (a0 :term))
                             (a1 :term))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<<=) :term->term->form) (a0 :term))
                            (a1 :term))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [17]
        by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),16;
    qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),17;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),15;
  !(a:form).
      (!(q:form).
           ((gform:form->num) (a:form) = (gform:form->num) (q:form)) =
           (a:form) =
           (q:form))
      ==> (!(q:form).
               ((gform:form->num) ((Not:form->form) (a:form)) =
                (gform:form->num) (q:form)) =
               (Not:form->form) (a:form) =
               (q:form)) [18]
  proof
    let a be form;
    (!(q:form).
         ((gform:form->num) (a:form) = (gform:form->num) (q:form)) =
         (a:form) =
         (q:form))
    ==> (!(q:form).
             ((gform:form->num) ((Not:form->form) (a:form)) =
              (gform:form->num) (q:form)) =
             (Not:form->form) (a:form) =
             (q:form)) [19]
    proof
      assume !(q:form).
                 ((gform:form->num) (a:form) =
                  (gform:form->num) (q:form)) =
                 (a:form) =
                 (q:form) [20];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num) ((Not :form->form) (a :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool) ((Not :form->form) (a :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num) ((Not :form->form) (a :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool) ((Not :form->form) (a :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0 :term).
            (((!) :(term->bool)->bool)
             (\(a1 :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) ((Not :form->form) (a :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
               ((((=) :form->form->bool) ((Not :form->form) (a :form)))
                ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0 :term).
             (((!) :(term->bool)->bool)
              (\(a1 :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) ((Not :form->form) (a :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
                ((((=) :form->form->bool)
                  ((Not :form->form) (a :form)))
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) ((Not :form->form) (a :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))
                 ((((=) :form->form->bool)
                   ((Not :form->form) (a :form)))
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a' :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) ((Not :form->form) (a :form))))
                    ((gform :form->num) (a' :form))))
                  ((((=) :form->form->bool)
                    ((Not :form->form) (a :form))) (a' :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) ((Not :form->form) (a :form))))
                   ((gform :form->num) ((Not :form->form) (a' :form)))))
                 ((((=) :form->form->bool)
                   ((Not :form->form) (a :form)))
                  ((Not :form->form) (a' :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0 :form).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((Not :form->form) (a :form))))
                         ((gform :form->num) (a0 :form))))
                       ((((=) :form->form->bool)
                         ((Not :form->form) (a :form))) (a0 :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((Not :form->form) (a :form))))
                        ((gform :form->num) (a1 :form))))
                      ((((=) :form->form->bool)
                        ((Not :form->form) (a :form))) (a1 :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((Not :form->form) (a :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form)))))
                    ((((=) :form->form->bool)
                      ((Not :form->form) (a :form)))
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0 :form).
                 (((!) :(form->bool)->bool)
                  (\(a1 :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((Not :form->form) (a :form))))
                          ((gform :form->num) (a0 :form))))
                        ((((=) :form->form->bool)
                          ((Not :form->form) (a :form))) (a0 :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((Not :form->form) (a :form))))
                         ((gform :form->num) (a1 :form))))
                       ((((=) :form->form->bool)
                         ((Not :form->form) (a :form))) (a1 :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((Not :form->form) (a :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form)))))
                     ((((=) :form->form->bool)
                       ((Not :form->form) (a :form)))
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0 :form).
                  (((!) :(form->bool)->bool)
                   (\(a1 :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((Not :form->form) (a :form))))
                           ((gform :form->num) (a0 :form))))
                         ((((=) :form->form->bool)
                           ((Not :form->form) (a :form))) (a0 :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((Not :form->form) (a :form))))
                          ((gform :form->num) (a1 :form))))
                        ((((=) :form->form->bool)
                          ((Not :form->form) (a :form))) (a1 :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((Not :form->form) (a :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))))
                      ((((=) :form->form->bool)
                        ((Not :form->form) (a :form)))
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0 :form).
                   (((!) :(form->bool)->bool)
                    (\(a1 :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((Not :form->form) (a :form))))
                            ((gform :form->num) (a0 :form))))
                          ((((=) :form->form->bool)
                            ((Not :form->form) (a :form))) (a0 :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((Not :form->form) (a :form))))
                           ((gform :form->num) (a1 :form))))
                         ((((=) :form->form->bool)
                           ((Not :form->form) (a :form))) (a1 :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((Not :form->form) (a :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form)))))
                       ((((=) :form->form->bool)
                         ((Not :form->form) (a :form)))
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0 :num).
                    (((!) :(form->bool)->bool)
                     (\(a1 :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((Not :form->form) (a :form))))
                           ((gform :form->num) (a1 :form))))
                         ((((=) :form->form->bool)
                           ((Not :form->form) (a :form))) (a1 :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((Not :form->form) (a :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form)))))
                        ((((=) :form->form->bool)
                          ((Not :form->form) (a :form)))
                         (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0 :num).
                   (((!) :(form->bool)->bool)
                    (\(a1 :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((Not :form->form) (a :form))))
                          ((gform :form->num) (a1 :form))))
                        ((((=) :form->form->bool)
                          ((Not :form->form) (a :form))) (a1 :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((Not :form->form) (a :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form)))))
                       ((((=) :form->form->bool)
                         ((Not :form->form) (a :form)))
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [21]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCT),20,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),19;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
               ((gform :form->num) (q :form))))
             ((((=) :form->form->bool) (a0 :form)) (q :form))))))
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
              ((gform :form->num) (q :form))))
            ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool)
            ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
           (q :form)))))))))) [22]
  proof
    let a0 a1 be form;
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool) (a1 :form)) (q :form))))))
     ((((==>) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool) (a0 :form)) (q :form))))))
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
          (q :form))))))) [23]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [24];
      assume !(q:form).
                 ((gform:form->num) (a0:form) =
                  (gform:form->num) (q:form)) =
                 (a0:form) =
                 (q:form) [25];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((&&) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((&&) :form->form->form) (a0 :form))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((&&) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((&&) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [26]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),25,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCT),25,24,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),23;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
               ((gform :form->num) (q :form))))
             ((((=) :form->form->bool) (a0 :form)) (q :form))))))
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
              ((gform :form->num) (q :form))))
            ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((||) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool)
            ((((||) :form->form->form) (a0 :form)) (a1 :form)))
           (q :form)))))))))) [27]
  proof
    let a0 a1 be form;
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool) (a1 :form)) (q :form))))))
     ((((==>) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool) (a0 :form)) (q :form))))))
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((||) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((||) :form->form->form) (a0 :form)) (a1 :form)))
          (q :form))))))) [28]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [29];
      assume !(q:form).
                 ((gform:form->num) (a0:form) =
                  (gform:form->num) (q:form)) =
                 (a0:form) =
                 (q:form) [30];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((||) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((||) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((||) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((||) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((||) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((||) :form->form->form) (a0 :form))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((||) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((||) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [31]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),30,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCT),30,29,31;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),28;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
               ((gform :form->num) (q :form))))
             ((((=) :form->form->bool) (a0 :form)) (q :form))))))
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
              ((gform :form->num) (q :form))))
            ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool)
            ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
           (q :form)))))))))) [32]
  proof
    let a0 a1 be form;
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool) (a1 :form)) (q :form))))))
     ((((==>) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool) (a0 :form)) (q :form))))))
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
          (q :form))))))) [33]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [34];
      assume !(q:form).
                 ((gform:form->num) (a0:form) =
                  (gform:form->num) (q:form)) =
                 (a0:form) =
                 (q:form) [35];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((-->) :form->form->form) (a0 :form))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((-->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [36]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),35,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCT),35,34,36;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),33;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
               ((gform :form->num) (q :form))))
             ((((=) :form->form->bool) (a0 :form)) (q :form))))))
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
              ((gform :form->num) (q :form))))
            ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool)
            ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
           (q :form)))))))))) [37]
  proof
    let a0 a1 be form;
    ((((==>) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (a1 :form)))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool) (a1 :form)) (q :form))))))
     ((((==>) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(q :form).
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (a0 :form)))
            ((gform :form->num) (q :form))))
          ((((=) :form->form->bool) (a0 :form)) (q :form))))))
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (q :form))))
         ((((=) :form->form->bool)
           ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
          (q :form))))))) [38]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [39];
      assume !(q:form).
                 ((gform:form->num) (a0:form) =
                  (gform:form->num) (q:form)) =
                 (a0:form) =
                 (q:form) [40];
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form)))) ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form))) (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form))) (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form))) (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       ((((<->) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              ((((<->) :form->form->form) (a0 :form))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             ((((<->) :form->form->form) (a0 :form))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            ((((<->) :form->form->form) (a0 :form))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [41]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),40,39;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC form_INDUCT),40,39,41;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),38;
  !(a0:num) (a1:form).
      (!(q:form).
           ((gform:form->num) (a1:form) = (gform:form->num) (q:form)) =
           (a1:form) =
           (q:form))
      ==> (!(q:form).
               ((gform:form->num)
                ((!! :num->form->form) (a0:num) (a1:form)) =
                (gform:form->num) (q:form)) =
               (!! :num->form->form) (a0:num) (a1:form) =
               (q:form)) [42]
  proof
    let a0 be num;
    let a1 be form;
    (!(q:form).
         ((gform:form->num) (a1:form) = (gform:form->num) (q:form)) =
         (a1:form) =
         (q:form))
    ==> (!(q:form).
             ((gform:form->num)
              ((!! :num->form->form) (a0:num) (a1:form)) =
              (gform:form->num) (q:form)) =
             (!! :num->form->form) (a0:num) (a1:form) =
             (q:form)) [43]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [44];
      !(a0':num) (a1':form).
          ((NPAIR:num->num->num) 9
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))) =
           (gform:form->num) (a1':form)) =
          (!! :num->form->form) (a0:num) (a1:form) =
          (a1':form)
          ==> ((number:num->num) (a0:num) = (number:num->num) (a0':num) /\
               (a1:form) = (a1':form)) =
              ((a0:num) = (a0':num) /\ (a1:form) = (a1':form)) [45]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GTERM_INJ; NUMBER_INJ]),44;
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             (((!! :num->form->form) (a0 :num)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           (((!! :num->form->form) (a0 :num)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              (((!! :num->form->form) (a0 :num)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            (((!! :num->form->form) (a0 :num)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   (((!! :num->form->form) (a0 :num)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 (((!! :num->form->form) (a0 :num)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    (((!! :num->form->form) (a0 :num)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  (((!! :num->form->form) (a0 :num)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   (((!! :num->form->form) (a0 :num)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((!! :num->form->form) (a0 :num)) (a1 :form))))
                    ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    (((!! :num->form->form) (a0 :num)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   (((!! :num->form->form) (a0 :num)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))
                       (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        (((!! :num->form->form) (a0 :num)) (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      (((!! :num->form->form) (a0 :num)) (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         (((!! :num->form->form) (a0 :num)) (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       (((!! :num->form->form) (a0 :num)) (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((!! :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              (((!! :num->form->form) (a0 :num))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((!! :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((!! :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [46]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),44,45;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCT),44,46;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),43;
  !(a0:num) (a1:form).
      (!(q:form).
           ((gform:form->num) (a1:form) = (gform:form->num) (q:form)) =
           (a1:form) =
           (q:form))
      ==> (!(q:form).
               ((gform:form->num)
                ((?? :num->form->form) (a0:num) (a1:form)) =
                (gform:form->num) (q:form)) =
               (?? :num->form->form) (a0:num) (a1:form) =
               (q:form)) [47]
  proof
    let a0 be num;
    let a1 be form;
    (!(q:form).
         ((gform:form->num) (a1:form) = (gform:form->num) (q:form)) =
         (a1:form) =
         (q:form))
    ==> (!(q:form).
             ((gform:form->num)
              ((?? :num->form->form) (a0:num) (a1:form)) =
              (gform:form->num) (q:form)) =
             (?? :num->form->form) (a0:num) (a1:form) =
             (q:form)) [48]
    proof
      assume !(q:form).
                 ((gform:form->num) (a1:form) =
                  (gform:form->num) (q:form)) =
                 (a1:form) =
                 (q:form) [49];
      !(a0':num) (a1':form).
          ((NPAIR:num->num->num) 10
           ((NPAIR:num->num->num) ((number:num->num) (a0:num))
           ((gform:form->num) (a1:form))) =
           (gform:form->num) (a1':form)) =
          (?? :num->form->form) (a0:num) (a1:form) =
          (a1':form)
          ==> ((number:num->num) (a0:num) = (number:num->num) (a0':num) /\
               (a1:form) = (a1':form)) =
              ((a0:num) = (a0':num) /\ (a1:form) = (a1':form)) [50]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GTERM_INJ; NUMBER_INJ]),49;
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             (((?? :num->form->form) (a0 :num)) (a1 :form))))
           ((gform :form->num) (False :form))))
         ((((=) :form->form->bool)
           (((?? :num->form->form) (a0 :num)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              (((?? :num->form->form) (a0 :num)) (a1 :form))))
            ((gform :form->num) (True :form))))
          ((((=) :form->form->bool)
            (((?? :num->form->form) (a0 :num)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(a0' :term).
            (((!) :(term->bool)->bool)
             (\(a1' :term).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   (((?? :num->form->form) (a0 :num)) (a1 :form))))
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0' :term)) (a1' :term)))))
               ((((=) :form->form->bool)
                 (((?? :num->form->form) (a0 :num)) (a1 :form)))
                ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a0' :term).
             (((!) :(term->bool)->bool)
              (\(a1' :term).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    (((?? :num->form->form) (a0 :num)) (a1 :form))))
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))
                ((((=) :form->form->bool)
                  (((?? :num->form->form) (a0 :num)) (a1 :form)))
                 ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0' :term).
              (((!) :(term->bool)->bool)
               (\(a1' :term).
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((?? :num->form->form) (a0 :num)) (a1 :form))))
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0' :term))
                     (a1' :term)))))
                 ((((=) :form->form->bool)
                   (((?? :num->form->form) (a0 :num)) (a1 :form)))
                  ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form))))
                    ((gform :form->num) (a :form))))
                  ((((=) :form->form->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))
                   (a :form))))
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((?? :num->form->form) (a0 :num)) (a1 :form))))
                   ((gform :form->num) ((Not :form->form) (a :form)))))
                 ((((=) :form->form->bool)
                   (((?? :num->form->form) (a0 :num)) (a1 :form)))
                  ((Not :form->form) (a :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(a0' :form).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num) (a0' :form))))
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        (a0' :form))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))))
                        ((gform :form->num) (a1' :form))))
                      ((((=) :form->form->bool)
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))
                       (a1' :form)))))
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        (((?? :num->form->form) (a0 :num)) (a1 :form))))
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))
                    ((((=) :form->form->bool)
                      (((?? :num->form->form) (a0 :num)) (a1 :form)))
                     ((((&&) :form->form->form) (a0' :form))
                      (a1' :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(a0' :form).
                 (((!) :(form->bool)->bool)
                  (\(a1' :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a0' :form))))
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))) (a0' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num) (a1' :form))))
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        (a1' :form)))))
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))
                       ((gform :form->num)
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))
                     ((((=) :form->form->bool)
                       (((?? :num->form->form) (a0 :num)) (a1 :form)))
                      ((((||) :form->form->form) (a0' :form))
                       (a1' :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a0' :form).
                  (((!) :(form->bool)->bool)
                   (\(a1' :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((?? :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a0' :form))))
                         ((((=) :form->form->bool)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))) (a0' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))) (a1' :form)))))
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))))
                        ((gform :form->num)
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))
                      ((((=) :form->form->bool)
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))
                       ((((-->) :form->form->form) (a0' :form))
                        (a1' :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((gform :form->num)
                              (((?? :num->form->form) (a0 :num))
                               (a1 :form))))
                            ((gform :form->num) (a0' :form))))
                          ((((=) :form->form->bool)
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form))) (a0' :form))))
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((?? :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))) (a1' :form)))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num)
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        ((((<->) :form->form->form) (a0' :form))
                         (a1' :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(a0' :num).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      ((((==>) :bool->bool->bool)
                        ((((=) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((gform :form->num)
                             (((?? :num->form->form) (a0 :num))
                              (a1 :form))))
                           ((gform :form->num) (a1' :form))))
                         ((((=) :form->form->bool)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))) (a1' :form))))
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num)
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form)))
                         (((!! :num->form->form) (a0' :num))
                          (a1' :form))))))))))
                 (((!) :(num->bool)->bool)
                  (\(a0' :num).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     ((((==>) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num)
                            (((?? :num->form->form) (a0 :num))
                             (a1 :form))))
                          ((gform :form->num) (a1' :form))))
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))) (a1' :form))))
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num)
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form))))
                         ((gform :form->num)
                          (((?? :num->form->form) (a0' :num))
                           (a1' :form)))))
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        (((?? :num->form->form) (a0' :num))
                         (a1' :form)))))))))))))))))))) [51]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [form_DISTINCT; form_INJ; gform; NPAIR_INJ; ARITH_EQ]),49,50;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC form_INDUCT),49,51;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),48;
  ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((=) :bool->bool->bool)
        ((((=) :num->num->bool) ((gform :form->num) (False :form)))
         ((gform :form->num) (q :form))))
       ((((=) :form->form->bool) (False :form)) (q :form))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(q :form).
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool) ((gform :form->num) (True :form)))
          ((gform :form->num) (q :form))))
        ((((=) :form->form->bool) (True :form)) (q :form))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))
               ((gform :form->num) (q :form))))
             ((((=) :form->form->bool)
               ((((===) :term->term->form) (a0 :term)) (a1 :term)))
              (q :form))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                ((gform :form->num) (q :form))))
              ((((=) :form->form->bool)
                ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
               (q :form))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                 ((gform :form->num) (q :form))))
               ((((=) :form->form->bool)
                 ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                (q :form))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (a :form)))
                  ((gform :form->num) (q :form))))
                ((((=) :form->form->bool) (a :form)) (q :form))))))
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) ((Not :form->form) (a :form))))
                 ((gform :form->num) (q :form))))
               ((((=) :form->form->bool) ((Not :form->form) (a :form)))
                (q :form)))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (a0 :form)))
                       ((gform :form->num) (q :form))))
                     ((((=) :form->form->bool) (a0 :form)) (q :form))))))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (a1 :form)))
                      ((gform :form->num) (q :form))))
                    ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))) ((gform :form->num) (q :form))))
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                   (q :form)))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (a0 :form)))
                        ((gform :form->num) (q :form))))
                      ((((=) :form->form->bool) (a0 :form)) (q :form))))))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (a1 :form)))
                       ((gform :form->num) (q :form))))
                     ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
                (((!) :(form->bool)->bool)
                 (\(q :form).
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))) ((gform :form->num) (q :form))))
                   ((((=) :form->form->bool)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                    (q :form)))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (a0 :form)))
                         ((gform :form->num) (q :form))))
                       ((((=) :form->form->bool) (a0 :form)) (q :form))))))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (a1 :form)))
                        ((gform :form->num) (q :form))))
                      ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((=) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))) ((gform :form->num) (q :form))))
                    ((((=) :form->form->bool)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form))) (q :form)))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((((=) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (a0 :form)))
                          ((gform :form->num) (q :form))))
                        ((((=) :form->form->bool) (a0 :form))
                         (q :form))))))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (a1 :form)))
                         ((gform :form->num) (q :form))))
                       ((((=) :form->form->bool) (a1 :form)) (q :form)))))))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))) ((gform :form->num) (q :form))))
                     ((((=) :form->form->bool)
                       ((((<->) :form->form->form) (a0 :form))
                        (a1 :form))) (q :form)))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((=) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (a1 :form)))
                         ((gform :form->num) (q :form))))
                       ((((=) :form->form->bool) (a1 :form)) (q :form))))))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form))))
                        ((gform :form->num) (q :form))))
                      ((((=) :form->form->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))
                       (q :form)))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (a1 :form)))
                        ((gform :form->num) (q :form))))
                      ((((=) :form->form->bool) (a1 :form)) (q :form))))))
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((=) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num)
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))
                       ((gform :form->num) (q :form))))
                     ((((=) :form->form->bool)
                       (((?? :num->form->form) (a0 :num)) (a1 :form)))
                      (q :form))))))))))))))))))))) [52]
    by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),3,5,6,10,14,18,22,27,32,37,42,47;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),52;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful case theorems.                                                     *)
(* ------------------------------------------------------------------------- *)

let GTERM_CASES = Miz3_inline.prove
 (`((gterm u = NPAIR 0 (number x)) <=> (u = V x)) /\
   ((gterm u = NPAIR 1 0) <=> (u = Z)) /\
   ((gterm u = NPAIR 2 n) <=> (?t. (u = Suc t) /\ (gterm t = n))) /\
   ((gterm u = NPAIR 3 (NPAIR m n)) <=>
          (?s t. (u = s ++ t) /\ (gterm s = m) /\ (gterm t = n))) /\
   ((gterm u = NPAIR 4 (NPAIR m n)) <=>
          (?s t. (u = s ** t) /\ (gterm s = m) /\ (gterm t = n)))`,
  ("@binding:Arithmetic/tarski.ml:97:4:GTERM_CASES:0", {miz|parameter x m n be num;
parameter u be term;
((gterm:term->num) (u:term) =
 (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
(u:term) =
(V:num->term) (x:num) /\
((gterm:term->num) (u:term) = (NPAIR:num->num->num) 1 0) =
(u:term) =
(Z:term) /\
((gterm:term->num) (u:term) = (NPAIR:num->num->num) 2 (n:num)) =
(?(t:term).
     (u:term) = (Suc:term->term) (t:term) /\
     (gterm:term->num) (t:term) = (n:num)) /\
((gterm:term->num) (u:term) =
 (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
(?(s:term) (t:term).
     (u:term) = (s:term) ++ (t:term) /\
     (gterm:term->num) (s:term) = (m:num) /\
     (gterm:term->num) (t:term) = (n:num)) /\
((gterm:term->num) (u:term) =
 (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
(?(s:term) (t:term).
     (u:term) = (s:term) ** (t:term) /\
     (gterm:term->num) (s:term) = (m:num) /\
     (gterm:term->num) (t:term) = (n:num)) [1]
proof
  ((gterm:term->num) (Z:term) =
   (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
  (Z:term) =
  (V:num->term) (x:num) /\
  ((gterm:term->num) (Z:term) = (NPAIR:num->num->num) 1 0) =
  (Z:term) =
  (Z:term) /\
  ((gterm:term->num) (Z:term) = (NPAIR:num->num->num) 2 (n:num)) =
  (?(t:term).
       (Z:term) = (Suc:term->term) (t:term) /\
       (gterm:term->num) (t:term) = (n:num)) /\
  ((gterm:term->num) (Z:term) =
   (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
  (?(s:term) (t:term).
       (Z:term) = (s:term) ++ (t:term) /\
       (gterm:term->num) (s:term) = (m:num) /\
       (gterm:term->num) (t:term) = (n:num)) /\
  ((gterm:term->num) (Z:term) =
   (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
  (?(s:term) (t:term).
       (Z:term) = (s:term) ** (t:term) /\
       (gterm:term->num) (s:term) = (m:num) /\
       (gterm:term->num) (t:term) = (n:num)) [2] by ASM_REWRITE_TAC
  [gterm; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; term_DISTINCT; term_INJ];
  !(a:num).
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
      (V:num->term) (a:num) =
      (V:num->term) (x:num) /\
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (NPAIR:num->num->num) 1 0) =
      (V:num->term) (a:num) =
      (Z:term) /\
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (NPAIR:num->num->num) 2 (n:num)) =
      (?(t:term).
           (V:num->term) (a:num) = (Suc:term->term) (t:term) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (V:num->term) (a:num) = (s:term) ++ (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((V:num->term) (a:num)) =
       (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (V:num->term) (a:num) = (s:term) ** (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) [3]
  proof
    let a be num;
  qed from ASM_REWRITE_TAC
  [gterm; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; term_DISTINCT; term_INJ];
  !(a:term).
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
      (Suc:term->term) (a:term) =
      (V:num->term) (x:num) /\
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (NPAIR:num->num->num) 1 0) =
      (Suc:term->term) (a:term) =
      (Z:term) /\
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (NPAIR:num->num->num) 2 (n:num)) =
      (?(t:term).
           (Suc:term->term) (a:term) = (Suc:term->term) (t:term) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (Suc:term->term) (a:term) = (s:term) ++ (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((Suc:term->term) (a:term)) =
       (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (Suc:term->term) (a:term) = (s:term) ** (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) [4]
  proof
    let a be term;
    ((gterm:term->num) (a:term) = (n:num)) =
    (?(t:term).
     (a:term) = (t:term) /\ (gterm:term->num) (t:term) = (n:num)) [5]
      from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gterm; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; term_DISTINCT; term_INJ]),5;
  !(a0:term) (a1:term).
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
      (a0:term) ++ (a1:term) =
      (V:num->term) (x:num) /\
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (NPAIR:num->num->num) 1 0) =
      (a0:term) ++ (a1:term) =
      (Z:term) /\
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (NPAIR:num->num->num) 2 (n:num)) =
      (?(t:term).
           (a0:term) ++ (a1:term) = (Suc:term->term) (t:term) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (a0:term) ++ (a1:term) = (s:term) ++ (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((a0:term) ++ (a1:term)) =
       (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (a0:term) ++ (a1:term) = (s:term) ** (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) [6]
  proof
    let a0 a1 be term;
    ((gterm:term->num) (a0:term) = (m:num) /\
     (gterm:term->num) (a1:term) = (n:num)) =
    (?(s:term) (t:term).
         ((a0:term) = (s:term) /\ (a1:term) = (t:term)) /\
         (gterm:term->num) (s:term) = (m:num) /\
         (gterm:term->num) (t:term) = (n:num)) [7] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gterm; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; term_DISTINCT; term_INJ]),7;
  !(a0:term) (a1:term).
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (NPAIR:num->num->num) 0 ((number:num->num) (x:num))) =
      (a0:term) ** (a1:term) =
      (V:num->term) (x:num) /\
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (NPAIR:num->num->num) 1 0) =
      (a0:term) ** (a1:term) =
      (Z:term) /\
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (NPAIR:num->num->num) 2 (n:num)) =
      (?(t:term).
           (a0:term) ** (a1:term) = (Suc:term->term) (t:term) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (NPAIR:num->num->num) 3 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (a0:term) ** (a1:term) = (s:term) ++ (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) /\
      ((gterm:term->num) ((a0:term) ** (a1:term)) =
       (NPAIR:num->num->num) 4 ((NPAIR:num->num->num) (m:num) (n:num))) =
      (?(s:term) (t:term).
           (a0:term) ** (a1:term) = (s:term) ** (t:term) /\
           (gterm:term->num) (s:term) = (m:num) /\
           (gterm:term->num) (t:term) = (n:num)) [8]
  proof
    let a0 a1 be term;
    ((gterm:term->num) (a0:term) = (m:num) /\
     (gterm:term->num) (a1:term) = (n:num)) =
    (?(s:term) (t:term).
         ((a0:term) = (s:term) /\ (a1:term) = (t:term)) /\
         (gterm:term->num) (s:term) = (m:num) /\
         (gterm:term->num) (t:term) = (n:num)) [9] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gterm; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; term_DISTINCT; term_INJ]),9;
qed
  by MIZ3_HOL_BRANCHES [] 5 (STRUCT_CASES_TAC (SPEC (parse_term "u:term") term_CASES)),2,3,4,6,8;
|miz}));;

let GFORM_CASES = Miz3_inline.prove
 (`((gform r = NPAIR 0 0) <=> (r = False)) /\
   ((gform r = NPAIR 0 1) <=> (r = True)) /\
   ((gform r = NPAIR 1 (NPAIR m n)) <=>
        (?s t. (r = s === t) /\ (gterm s = m) /\ (gterm t = n))) /\
   ((gform r = NPAIR 2 (NPAIR m n)) <=>
        (?s t. (r = s << t) /\ (gterm s = m) /\ (gterm t = n))) /\
   ((gform r = NPAIR 3 (NPAIR m n)) <=>
        (?s t. (r = s <<= t) /\ (gterm s = m) /\ (gterm t = n))) /\
   ((gform r = NPAIR 4 n) = (?p. (r = Not p) /\ (gform p = n))) /\
   ((gform r = NPAIR 5 (NPAIR m n)) <=>
        (?p q. (r = p && q) /\ (gform p = m) /\ (gform q = n))) /\
   ((gform r = NPAIR 6 (NPAIR m n)) <=>
        (?p q. (r = p || q) /\ (gform p = m) /\ (gform q = n))) /\
   ((gform r = NPAIR 7 (NPAIR m n)) <=>
        (?p q. (r = p --> q) /\ (gform p = m) /\ (gform q = n))) /\
   ((gform r = NPAIR 8 (NPAIR m n)) <=>
        (?p q. (r = p <-> q) /\ (gform p = m) /\ (gform q = n))) /\
   ((gform r = NPAIR 9 (NPAIR (number x) n)) <=>
        (?p. (r = !!x p) /\ (gform p = n))) /\
   ((gform r = NPAIR 10 (NPAIR (number x) n)) <=>
        (?p. (r = ??x p) /\ (gform p = n)))`,
  ("@binding:Arithmetic/tarski.ml:110:4:GFORM_CASES:0", {miz|parameter m x n be num;
parameter r be form;
((((/\) :bool->bool->bool)
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool) ((gform :form->num) (r :form)))
     (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
      ((NUMERAL :num->num) (_0 :num)))))
   ((((=) :form->form->bool) (r :form)) (False :form))))
 ((((/\) :bool->bool->bool)
   ((((=) :bool->bool->bool)
     ((((=) :num->num->bool) ((gform :form->num) (r :form)))
      (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((=) :form->form->bool) (r :form)) (True :form))))
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool) ((gform :form->num) (r :form)))
       (((NPAIR :num->num->num)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        (((NPAIR :num->num->num) (m :num)) (n :num)))))
     (((?) :(term->bool)->bool)
      (\(s :term).
       (((?) :(term->bool)->bool)
        (\(t :term).
         ((((/\) :bool->bool->bool)
           ((((=) :form->form->bool) (r :form))
            ((((===) :term->term->form) (s :term)) (t :term))))
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
             (m :num)))
           ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
            (n :num))))))))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool) ((gform :form->num) (r :form)))
        (((NPAIR :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((NPAIR :num->num->num) (m :num)) (n :num)))))
      (((?) :(term->bool)->bool)
       (\(s :term).
        (((?) :(term->bool)->bool)
         (\(t :term).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (r :form))
             ((((<<) :term->term->form) (s :term)) (t :term))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
              (m :num)))
            ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
             (n :num))))))))))
    ((((/\) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((((=) :num->num->bool) ((gform :form->num) (r :form)))
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num)
            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((NPAIR :num->num->num) (m :num)) (n :num)))))
       (((?) :(term->bool)->bool)
        (\(s :term).
         (((?) :(term->bool)->bool)
          (\(t :term).
           ((((/\) :bool->bool->bool)
             ((((=) :form->form->bool) (r :form))
              ((((<<=) :term->term->form) (s :term)) (t :term))))
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
               (m :num)))
             ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
              (n :num))))))))))
     ((((/\) :bool->bool->bool)
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool) ((gform :form->num) (r :form)))
          (((NPAIR :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           (n :num))))
        (((?) :(form->bool)->bool)
         (\(p :form).
          ((((/\) :bool->bool->bool)
            ((((=) :form->form->bool) (r :form))
             ((Not :form->form) (p :form))))
           ((((=) :num->num->bool) ((gform :form->num) (p :form)))
            (n :num)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (r :form)))
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((NPAIR :num->num->num) (m :num)) (n :num)))))
         (((?) :(form->bool)->bool)
          (\(p :form).
           (((?) :(form->bool)->bool)
            (\(q :form).
             ((((/\) :bool->bool->bool)
               ((((=) :form->form->bool) (r :form))
                ((((&&) :form->form->form) (p :form)) (q :form))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 (m :num)))
               ((((=) :num->num->bool) ((gform :form->num) (q :form)))
                (n :num))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (r :form)))
            (((NPAIR :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((NPAIR :num->num->num) (m :num)) (n :num)))))
          (((?) :(form->bool)->bool)
           (\(p :form).
            (((?) :(form->bool)->bool)
             (\(q :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (r :form))
                 ((((||) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (m :num)))
                ((((=) :num->num->bool) ((gform :form->num) (q :form)))
                 (n :num))))))))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (r :form)))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             (((?) :(form->bool)->bool)
              (\(q :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (r :form))
                  ((((-->) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (q :form))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (r :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (r :form))
                   ((((<->) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (q :form))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool) ((gform :form->num) (r :form)))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((NPAIR :num->num->num) ((number :num->num) (x :num)))
                 (n :num)))))
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (r :form))
                  (((!! :num->form->form) (x :num)) (p :form))))
                ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                 (n :num)))))))
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (r :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((NPAIR :num->num->num) ((number :num->num) (x :num)))
                (n :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (r :form))
                 (((?? :num->form->form) (x :num)) (p :form))))
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                (n :num))))))))))))))))) [1]
proof
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool) ((gform :form->num) (False :form)))
       (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :form->form->bool) (False :form)) (False :form))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool) ((gform :form->num) (False :form)))
        (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((=) :form->form->bool) (False :form)) (True :form))))
    ((((/\) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((((=) :num->num->bool) ((gform :form->num) (False :form)))
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (((NPAIR :num->num->num) (m :num)) (n :num)))))
       (((?) :(term->bool)->bool)
        (\(s :term).
         (((?) :(term->bool)->bool)
          (\(t :term).
           ((((/\) :bool->bool->bool)
             ((((=) :form->form->bool) (False :form))
              ((((===) :term->term->form) (s :term)) (t :term))))
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
               (m :num)))
             ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
              (n :num))))))))))
     ((((/\) :bool->bool->bool)
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool) ((gform :form->num) (False :form)))
          (((NPAIR :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (((NPAIR :num->num->num) (m :num)) (n :num)))))
        (((?) :(term->bool)->bool)
         (\(s :term).
          (((?) :(term->bool)->bool)
           (\(t :term).
            ((((/\) :bool->bool->bool)
              ((((=) :form->form->bool) (False :form))
               ((((<<) :term->term->form) (s :term)) (t :term))))
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
                (m :num)))
              ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
               (n :num))))))))))
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (False :form)))
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (((NPAIR :num->num->num) (m :num)) (n :num)))))
         (((?) :(term->bool)->bool)
          (\(s :term).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((=) :form->form->bool) (False :form))
                ((((<<=) :term->term->form) (s :term)) (t :term))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
                 (m :num)))
               ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
                (n :num))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (False :form)))
            (((NPAIR :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (n :num))))
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((=) :form->form->bool) (False :form))
               ((Not :form->form) (p :form))))
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (n :num)))))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (False :form)))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             (((?) :(form->bool)->bool)
              (\(q :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (False :form))
                  ((((&&) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (q :form))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num) (False :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (False :form))
                   ((((||) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (q :form))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (False :form)))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (False :form))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (False :form)))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num) (m :num)) (n :num)))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (False :form))
                     ((((<->) :form->form->form) (p :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (m :num)))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (q :form))) (n :num))))))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (False :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((NPAIR :num->num->num)
                    ((number :num->num) (x :num))) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (False :form))
                    (((!! :num->form->form) (x :num)) (p :form))))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (n :num)))))))
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (False :form)))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num)
                   ((number :num->num) (x :num))) (n :num)))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (False :form))
                   (((?? :num->form->form) (x :num)) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num))))))))))))))))) [2] by ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ];
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool) ((gform :form->num) (True :form)))
       (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :form->form->bool) (True :form)) (False :form))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool) ((gform :form->num) (True :form)))
        (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((=) :form->form->bool) (True :form)) (True :form))))
    ((((/\) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((((=) :num->num->bool) ((gform :form->num) (True :form)))
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (((NPAIR :num->num->num) (m :num)) (n :num)))))
       (((?) :(term->bool)->bool)
        (\(s :term).
         (((?) :(term->bool)->bool)
          (\(t :term).
           ((((/\) :bool->bool->bool)
             ((((=) :form->form->bool) (True :form))
              ((((===) :term->term->form) (s :term)) (t :term))))
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
               (m :num)))
             ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
              (n :num))))))))))
     ((((/\) :bool->bool->bool)
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool) ((gform :form->num) (True :form)))
          (((NPAIR :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (((NPAIR :num->num->num) (m :num)) (n :num)))))
        (((?) :(term->bool)->bool)
         (\(s :term).
          (((?) :(term->bool)->bool)
           (\(t :term).
            ((((/\) :bool->bool->bool)
              ((((=) :form->form->bool) (True :form))
               ((((<<) :term->term->form) (s :term)) (t :term))))
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
                (m :num)))
              ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
               (n :num))))))))))
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool) ((gform :form->num) (True :form)))
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (((NPAIR :num->num->num) (m :num)) (n :num)))))
         (((?) :(term->bool)->bool)
          (\(s :term).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((=) :form->form->bool) (True :form))
                ((((<<=) :term->term->form) (s :term)) (t :term))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
                 (m :num)))
               ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
                (n :num))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool) ((gform :form->num) (True :form)))
            (((NPAIR :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (n :num))))
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((=) :form->form->bool) (True :form))
               ((Not :form->form) (p :form))))
             ((((=) :num->num->bool) ((gform :form->num) (p :form)))
              (n :num)))))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool) ((gform :form->num) (True :form)))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(form->bool)->bool)
            (\(p :form).
             (((?) :(form->bool)->bool)
              (\(q :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (True :form))
                  ((((&&) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (q :form))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool) ((gform :form->num) (True :form)))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :(form->bool)->bool)
               (\(q :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (True :form))
                   ((((||) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (q :form))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) (True :form)))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (True :form))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (True :form)))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num) (m :num)) (n :num)))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (True :form))
                     ((((<->) :form->form->form) (p :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (m :num)))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (q :form))) (n :num))))))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) (True :form)))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((NPAIR :num->num->num)
                    ((number :num->num) (x :num))) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (True :form))
                    (((!! :num->form->form) (x :num)) (p :form))))
                  ((((=) :num->num->bool)
                    ((gform :form->num) (p :form))) (n :num)))))))
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) (True :form)))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((NPAIR :num->num->num)
                   ((number :num->num) (x :num))) (n :num)))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (True :form))
                   (((?? :num->form->form) (x :num)) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num))))))))))))))))) [3] from ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ];
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((===) :term->term->form) (a0 :term)) (a1 :term))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((===) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((===) :term->term->form) (a0 :term)) (a1 :term))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((===) :term->term->form) (a0 :term)) (a1 :term))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((===) :term->term->form) (a0 :term)) (a1 :term))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((===) :term->term->form) (a0 :term))
                      (a1 :term)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((===) :term->term->form) (a0 :term)) (a1 :term)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((===) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((===) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((===) :term->term->form) (a0 :term))
                      (a1 :term))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((===) :term->term->form) (a0 :term))
                           (a1 :term)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((===) :term->term->form) (a0 :term))
                        (a1 :term))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((===) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((===) :term->term->form) (a0 :term))
                         (a1 :term)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [4]
  proof
    let a0 a1 be term;
    ((gterm:term->num) (a0:term) = (m:num) /\
    (gterm:term->num) (a1:term) = (n:num)) =
    (?(s:term) (t:term).
     ((a0:term) = (s:term) /\ (a1:term) = (t:term)) /\
     (gterm:term->num) (s:term) = (m:num) /\
     (gterm:term->num) (t:term) = (n:num)) [5] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),5;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form) (a0 :term))
                           (a1 :term)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<<) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [6]
  proof
    let a0 a1 be term;
    ((gterm:term->num) (a0:term) = (m:num) /\
     (gterm:term->num) (a1:term) = (n:num)) =
    (?(s:term) (t:term).
         ((a0:term) = (s:term) /\ (a1:term) = (t:term)) /\
         (gterm:term->num) (s:term) = (m:num) /\
         (gterm:term->num) (t:term) = (n:num)) [7] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),7;
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((<<=) :term->term->form) (a0 :term))
                      (a1 :term)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((<<=) :term->term->form) (a0 :term))
                        (a1 :term)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<<=) :term->term->form) (a0 :term))
                      (a1 :term))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form) (a0 :term))
                           (a1 :term)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((<<=) :term->term->form) (a0 :term))
                        (a1 :term))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<<=) :term->term->form) (a0 :term))
                       (a1 :term))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [8]
  proof
    let a0 a1 be term;
    ((gterm:term->num) (a0:term) = (m:num) /\
     (gterm:term->num) (a1:term) = (n:num)) =
    (?(s:term) (t:term).
         ((a0:term) = (s:term) /\ (a1:term) = (t:term)) /\
         (gterm:term->num) (s:term) = (m:num) /\
         (gterm:term->num) (t:term) = (n:num)) [9] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),9;
  (((!) :(form->bool)->bool)
   (\(a :form).
    ((((/\) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((gform :form->num) ((Not :form->form) (a :form))))
         (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
          ((NUMERAL :num->num) (_0 :num)))))
       ((((=) :form->form->bool) ((Not :form->form) (a :form)))
        (False :form))))
     ((((/\) :bool->bool->bool)
       ((((=) :bool->bool->bool)
         ((((=) :num->num->bool)
           ((gform :form->num) ((Not :form->form) (a :form))))
          (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((=) :form->form->bool) ((Not :form->form) (a :form)))
         (True :form))))
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num) ((Not :form->form) (a :form))))
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (((NPAIR :num->num->num) (m :num)) (n :num)))))
         (((?) :(term->bool)->bool)
          (\(s :term).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((=) :form->form->bool) ((Not :form->form) (a :form)))
                ((((===) :term->term->form) (s :term)) (t :term))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool) ((gterm :term->num) (s :term)))
                 (m :num)))
               ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
                (n :num))))))))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num) ((Not :form->form) (a :form))))
            (((NPAIR :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((NPAIR :num->num->num) (m :num)) (n :num)))))
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool)
                  ((Not :form->form) (a :form)))
                 ((((<<) :term->term->form) (s :term)) (t :term))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (s :term))) (m :num)))
                ((((=) :num->num->bool) ((gterm :term->num) (t :term)))
                 (n :num))))))))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num) ((Not :form->form) (a :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((Not :form->form) (a :form)))
                  ((((<<=) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num) ((Not :form->form) (a :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (n :num))))
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool)
                  ((Not :form->form) (a :form)))
                 ((Not :form->form) (p :form))))
               ((((=) :num->num->bool) ((gform :form->num) (p :form)))
                (n :num)))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num) ((Not :form->form) (a :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(form->bool)->bool)
              (\(p :form).
               (((?) :(form->bool)->bool)
                (\(q :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((Not :form->form) (a :form)))
                    ((((&&) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (q :form))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num) ((Not :form->form) (a :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((NPAIR :num->num->num) (m :num)) (n :num)))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((Not :form->form) (a :form)))
                     ((((||) :form->form->form) (p :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (m :num)))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (q :form))) (n :num))))))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num) ((Not :form->form) (a :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((Not :form->form) (a :form)))
                      ((((-->) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) ((Not :form->form) (a :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((Not :form->form) (a :form)))
                       ((((<->) :form->form->form) (p :form))
                        (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num) ((Not :form->form) (a :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((NPAIR :num->num->num)
                      ((number :num->num) (x :num))) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((Not :form->form) (a :form)))
                      (((!! :num->form->form) (x :num)) (p :form))))
                    ((((=) :num->num->bool)
                      ((gform :form->num) (p :form))) (n :num)))))))
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num) ((Not :form->form) (a :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((NPAIR :num->num->num)
                     ((number :num->num) (x :num))) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((Not :form->form) (a :form)))
                     (((?? :num->form->form) (x :num)) (p :form))))
                   ((((=) :num->num->bool)
                     ((gform :form->num) (p :form))) (n :num))))))))))))))))))) [10]
  proof
    let a be form;
    ((gform:form->num) (a:form) = (n:num)) =
    (?(p:form).
         (a:form) = (p:form) /\ (gform:form->num) (p:form) = (n:num)) [11]
      from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),11;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [12]
  proof
    let a0 a1 be form;
    ((gform:form->num) (a0:form) = (m:num) /\
     (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form) (q:form).
         ((a0:form) = (p:form) /\ (a1:form) = (q:form)) /\
         (gform:form->num) (p:form) = (m:num) /\
         (gform:form->num) (q:form) = (n:num)) [13] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),13;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((||) :form->form->form) (a0 :form)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((||) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((||) :form->form->form) (a0 :form)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((||) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((||) :form->form->form) (a0 :form)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((||) :form->form->form) (a0 :form)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((||) :form->form->form) (a0 :form)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (a0 :form))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [14]
  proof
    let a0 a1 be form;
    ((gform:form->num) (a0:form) = (m:num) /\
     (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form) (q:form).
         ((a0:form) = (p:form) /\ (a1:form) = (q:form)) /\
         (gform:form->num) (p:form) = (m:num) /\
         (gform:form->num) (q:form) = (n:num)) [15] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),15;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [16]
  proof
    let a0 a1 be form;
    ((gform:form->num) (a0:form) = (m:num) /\
     (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form) (q:form).
         ((a0:form) = (p:form) /\ (a1:form) = (q:form)) /\
         (gform:form->num) (p:form) = (m:num) /\
         (gform:form->num) (q:form) = (n:num)) [17] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),17;
  (((!) :(form->bool)->bool)
   (\(a0 :form).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((<->) :form->form->form) (a0 :form))
                        (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       ((((<->) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [18]
  proof
    let a0 a1 be form;
    ((gform:form->num) (a0:form) = (m:num) /\
     (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form) (q:form).
         ((a0:form) = (p:form) /\ (a1:form) = (q:form)) /\
         (gform:form->num) (p:form) = (m:num) /\
         (gform:form->num) (q:form) = (n:num)) [19] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),19;
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             (((!! :num->form->form) (a0 :num)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           (((!! :num->form->form) (a0 :num)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              (((!! :num->form->form) (a0 :num)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            (((!! :num->form->form) (a0 :num)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               (((!! :num->form->form) (a0 :num)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   (((!! :num->form->form) (a0 :num)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                (((!! :num->form->form) (a0 :num)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((!! :num->form->form) (a0 :num)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 (((!! :num->form->form) (a0 :num)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((!! :num->form->form) (a0 :num)) (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  (((!! :num->form->form) (a0 :num)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((!! :num->form->form) (a0 :num)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   (((!! :num->form->form) (a0 :num)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       (((!! :num->form->form) (a0 :num)) (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    (((!! :num->form->form) (a0 :num)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((!! :num->form->form) (a0 :num)) (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       (((!! :num->form->form) (a0 :num)) (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((!! :num->form->form) (a0 :num)) (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [20]
  proof
    let a0 be num;
    let a1 be form;
    ((a0:num) = (x:num) /\ (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form).
         ((a0:num) = (x:num) /\ (a1:form) = (p:form)) /\
         (gform:form->num) (p:form) = (n:num)) [21] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),21;
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((/\) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((gform :form->num)
             (((?? :num->form->form) (a0 :num)) (a1 :form))))
           (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((=) :form->form->bool)
           (((?? :num->form->form) (a0 :num)) (a1 :form)))
          (False :form))))
       ((((/\) :bool->bool->bool)
         ((((=) :bool->bool->bool)
           ((((=) :num->num->bool)
             ((gform :form->num)
              (((?? :num->form->form) (a0 :num)) (a1 :form))))
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((=) :form->form->bool)
            (((?? :num->form->form) (a0 :num)) (a1 :form)))
           (True :form))))
        ((((/\) :bool->bool->bool)
          ((((=) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((gform :form->num)
               (((?? :num->form->form) (a0 :num)) (a1 :form))))
             (((NPAIR :num->num->num)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (((NPAIR :num->num->num) (m :num)) (n :num)))))
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   (((?? :num->form->form) (a0 :num)) (a1 :form)))
                  ((((===) :term->term->form) (s :term)) (t :term))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (s :term))) (m :num)))
                 ((((=) :num->num->bool)
                   ((gterm :term->num) (t :term))) (n :num))))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((((=) :num->num->bool)
               ((gform :form->num)
                (((?? :num->form->form) (a0 :num)) (a1 :form))))
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((NPAIR :num->num->num) (m :num)) (n :num)))))
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))
                   ((((<<) :term->term->form) (s :term)) (t :term))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (s :term))) (m :num)))
                  ((((=) :num->num->bool)
                    ((gterm :term->num) (t :term))) (n :num))))))))))
          ((((/\) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((gform :form->num)
                 (((?? :num->form->form) (a0 :num)) (a1 :form))))
               (((NPAIR :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((NPAIR :num->num->num) (m :num)) (n :num)))))
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((?? :num->form->form) (a0 :num)) (a1 :form)))
                    ((((<<=) :term->term->form) (s :term)) (t :term))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gterm :term->num) (s :term))) (m :num)))
                   ((((=) :num->num->bool)
                     ((gterm :term->num) (t :term))) (n :num))))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((gform :form->num)
                  (((?? :num->form->form) (a0 :num)) (a1 :form))))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (n :num))))
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))
                   ((Not :form->form) (p :form))))
                 ((((=) :num->num->bool)
                   ((gform :form->num) (p :form))) (n :num)))))))
            ((((/\) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((gform :form->num)
                   (((?? :num->form->form) (a0 :num)) (a1 :form))))
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((NPAIR :num->num->num) (m :num)) (n :num)))))
               (((?) :(form->bool)->bool)
                (\(p :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       (((?? :num->form->form) (a0 :num)) (a1 :form)))
                      ((((&&) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (m :num)))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (q :form))) (n :num))))))))))
             ((((/\) :bool->bool->bool)
               ((((=) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((gform :form->num)
                    (((?? :num->form->form) (a0 :num)) (a1 :form))))
                  (((NPAIR :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (((NPAIR :num->num->num) (m :num)) (n :num)))))
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))
                       ((((||) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((gform :form->num) (p :form))) (m :num)))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (q :form))) (n :num))))))))))
              ((((/\) :bool->bool->bool)
                ((((=) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((gform :form->num)
                     (((?? :num->form->form) (a0 :num)) (a1 :form))))
                   (((NPAIR :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((NPAIR :num->num->num) (m :num)) (n :num)))))
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        ((((-->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((gform :form->num) (p :form))) (m :num)))
                       ((((=) :num->num->bool)
                         ((gform :form->num) (q :form))) (n :num))))))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num) (m :num)) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form)))
                         ((((<->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((gform :form->num) (p :form))) (m :num)))
                        ((((=) :num->num->bool)
                          ((gform :form->num) (q :form))) (n :num))))))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((gform :form->num)
                       (((?? :num->form->form) (a0 :num)) (a1 :form))))
                     (((NPAIR :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      (((NPAIR :num->num->num)
                        ((number :num->num) (x :num))) (n :num)))))
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         (((?? :num->form->form) (a0 :num)) (a1 :form)))
                        (((!! :num->form->form) (x :num)) (p :form))))
                      ((((=) :num->num->bool)
                        ((gform :form->num) (p :form))) (n :num)))))))
                 ((((=) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((gform :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form))))
                    (((NPAIR :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     (((NPAIR :num->num->num)
                       ((number :num->num) (x :num))) (n :num)))))
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((=) :num->num->bool)
                       ((gform :form->num) (p :form))) (n :num))))))))))))))))))))) [22]
  proof
    let a0 be num;
    let a1 be form;
    ((a0:num) = (x:num) /\ (gform:form->num) (a1:form) = (n:num)) =
    (?(p:form).
         ((a0:num) = (x:num) /\ (a1:form) = (p:form)) /\
         (gform:form->num) (p:form) = (n:num)) [23] from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC
  [gform; NPAIR_INJ; ARITH_EQ; NUMBER_INJ; form_DISTINCT; form_INJ]),23;
qed
  by MIZ3_HOL_BRANCHES [] 12 (STRUCT_CASES_TAC (SPEC (parse_term "r:form") form_CASES)),2,3,4,6,8,10,12,14,16,18,20,22;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definability of "godel number of numeral n".                              *)
(* ------------------------------------------------------------------------- *)

let gnumeral = new_definition
  `gnumeral m n = (gterm(numeral m) = n)`;;

let arith_gnumeral1 = new_definition
 `arith_gnumeral1 a b = formsubst ((3 |-> a) ((4 |-> b) V))
       (??0 (??1
       (V 3 === arith_pair (V 0) (V 1) &&
        V 4 === arith_pair (Suc(V 0)) (arith_pair (numeral 2) (V 1)))))`;;

let ARITH_GNUMERAL1 = Miz3_inline.prove
 (`!v a b. holds v (arith_gnumeral1 a b) <=>
                ?x y. termval v a = NPAIR x y /\
                      termval v b = NPAIR (SUC x) (NPAIR 2 y)`,
  ("@binding:Arithmetic/tarski.ml:150:4:ARITH_GNUMERAL1:0", {miz|!(v:num->num) (a:term) (b:term).
    (holds:(num->num)->form->bool) (v:num->num)
    ((arith_gnumeral1:term->term->form) (a:term) (b:term)) =
    (?(x:num) (y:num).
         (termval:(num->num)->term->num) (v:num->num) (a:term) =
         (NPAIR:num->num->num) (x:num) (y:num) /\
         (termval:(num->num)->term->num) (v:num->num) (b:term) =
         (NPAIR:num->num->num) ((SUC:num->num) (x:num))
         ((NPAIR:num->num->num) 2 (y:num))) [1]
proof
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(a :term).
      (((!) :(term->bool)->bool)
       (\(b :term).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(a' :num).
            (((?) :(num->bool)->bool)
             (\(a'' :num).
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  (((termval :(num->num)->term->num)
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (a'' :num))
                     (((((|->) :num->num->(num->num)->num->num)
                        ((NUMERAL :num->num) (_0 :num))) (a' :num))
                      ((((o) :(term->num)->(num->term)->num->num)
                        ((termval :(num->num)->term->num)
                         (v :num->num)))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (a :term))
                        (((((|->) :num->term->(num->term)->num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (b :term)) (V :num->term)))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((termval :(num->num)->term->num)
                   (((((|->) :num->num->(num->num)->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (a'' :num))
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num) (_0 :num))) (a' :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (a :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (b :term)) (V :num->term)))))))
                  (((arith_pair :term->term->term)
                    ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               ((((=) :num->num->bool)
                 (((termval :(num->num)->term->num)
                   (((((|->) :num->num->(num->num)->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (a'' :num))
                    (((((|->) :num->num->(num->num)->num->num)
                       ((NUMERAL :num->num) (_0 :num))) (a' :num))
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (a :term))
                       (((((|->) :num->term->(num->term)->num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (b :term)) (V :num->term)))))))
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((termval :(num->num)->term->num)
                  (((((|->) :num->num->(num->num)->num->num)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (a'' :num))
                   (((((|->) :num->num->(num->num)->num->num)
                      ((NUMERAL :num->num) (_0 :num))) (a' :num))
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (((((|->) :num->term->(num->term)->num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (a :term))
                      (((((|->) :num->term->(num->term)->num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (b :term))
                       (V :num->term)))))))
                 (((arith_pair :term->term->term)
                   ((Suc :term->term)
                    ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
                  (((arith_pair :term->term->term)
                    ((numeral :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((V :num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
         (((?) :(num->bool)->bool)
          (\(x :num).
           (((?) :(num->bool)->bool)
            (\(y :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a :term)))
                (((NPAIR :num->num->num) (x :num)) (y :num))))
              ((((=) :num->num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 (b :term)))
               (((NPAIR :num->num->num) ((SUC :num->num) (x :num)))
                (((NPAIR :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (y :num)))))))))))))))) [2]
    by REWRITE_TAC [termval; ARITH_EQ; o_THM; valmod; ARITH_PAIR; TERMVAL_NUMERAL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_gnumeral1; holds; HOLDS_FORMSUBST]),2;
|miz}));;

let FV_GNUMERAL1 = Miz3_inline.prove
 (`!s t. FV(arith_gnumeral1 s t) = FVT s UNION FVT t`,
  ("@binding:Arithmetic/tarski.ml:157:4:FV_GNUMERAL1:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_gnumeral1:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1]
proof
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((=) :(num->bool)->(num->bool)->bool)
        ((FV :form->num->bool)
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term)
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
             (s :term))
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (t :term)) (V :num->term))))
          (((?? :num->form->form) ((NUMERAL :num->num) (_0 :num)))
           (((?? :num->form->form)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((((&&) :form->form->form)
              ((((===) :term->term->form)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((arith_pair :term->term->term)
                 ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
                ((V :num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((((===) :term->term->form)
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((arith_pair :term->term->term)
                ((Suc :term->term)
                 ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
               (((arith_pair :term->term->term)
                 ((numeral :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((V :num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((FVT :term->num->bool) (s :term)))
        ((FVT :term->num->bool) (t :term)))))))) [2]
    by FV_TAC [FVT_PAIR; FVT_NUMERAL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_gnumeral1]),2;
|miz}));;

let arith_gnumeral1' = new_definition
 `arith_gnumeral1' x y = arith_rtc arith_gnumeral1 x y`;;

let ARITH_GNUMERAL1' = Miz3_inline.prove
 (`!v s t. holds v (arith_gnumeral1' s t) <=>
              RTC (\a b. ?x y. a = NPAIR x y /\
                               b = NPAIR (SUC x) (NPAIR 2 y))
                  (termval v s) (termval v t)`,
  ("@binding:Arithmetic/tarski.ml:164:4:ARITH_GNUMERAL1':0", {miz|!(v:num->num) (s:term) (t:term).
    (holds:(num->num)->form->bool) (v:num->num)
    ((arith_gnumeral1':term->term->form) (s:term) (t:term)) =
    (RTC:(num->num->bool)->num->num->bool)
    (\(a:num) (b:num).
         ?(x:num) (y:num).
             (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
             (b:num) =
             (NPAIR:num->num->num) ((SUC:num->num) (x:num))
             ((NPAIR:num->num->num) 2 (y:num)))
    ((termval:(num->num)->term->num) (v:num->num) (s:term))
    ((termval:(num->num)->term->num) (v:num->num) (t:term)) [1]
proof
  !(v:num->num) (s:term) (t:term).
      (holds:(num->num)->form->bool) (v:num->num)
      ((arith_gnumeral1:term->term->form) (s:term) (t:term)) =
      (\(a:num) (b:num).
           ?(x:num) (y:num).
               (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
               (b:num) =
               (NPAIR:num->num->num) ((SUC:num->num) (x:num))
               ((NPAIR:num->num->num) 2 (y:num)))
      ((termval:(num->num)->term->num) (v:num->num) (s:term))
      ((termval:(num->num)->term->num) (v:num->num) (t:term)) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [ARITH_GNUMERAL1])));
  !(v:num->num) (s:term) (t:term).
      (holds:(num->num)->form->bool) (v:num->num)
      ((arith_rtc:(term->term->form)->term->term->form)
       (arith_gnumeral1:term->term->form)
       (s:term)
      (t:term)) =
      (RTC:(num->num->bool)->num->num->bool)
      (\(a:num) (b:num).
           ?(x:num) (y:num).
               (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
               (b:num) =
               (NPAIR:num->num->num) ((SUC:num->num) (x:num))
               ((NPAIR:num->num->num) 2 (y:num)))
      ((termval:(num->num)->term->num) (v:num->num) (s:term))
      ((termval:(num->num)->term->num) (v:num->num) (t:term)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ARITH_RTC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_gnumeral1']),3;
|miz}));;

let FV_GNUMERAL1' = Miz3_inline.prove
 (`!s t. FV(arith_gnumeral1' s t) = FVT s UNION FVT t`,
  ("@binding:Arithmetic/tarski.ml:172:4:FV_GNUMERAL1':0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_gnumeral1':term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1] by SIMP_TAC [arith_gnumeral1'; FV_RTC; FV_GNUMERAL1];
|miz}));;

let arith_gnumeral = new_definition
 `arith_gnumeral n p =
        formsubst ((0 |-> n) ((1 |-> p) V))
            (arith_gnumeral1' (arith_pair Z (numeral 3))
                              (arith_pair (V 0) (V 1)))`;;

let ARITH_GNUMERAL = Miz3_inline.prove
 (`!v s t. holds v (arith_gnumeral s t) <=>
            gnumeral (termval v s) (termval v t)`,
  ("@binding:Arithmetic/tarski.ml:182:4:ARITH_GNUMERAL:0", {miz|!(v:num->num) (s:term) (t:term).
    (holds:(num->num)->form->bool) (v:num->num)
    ((arith_gnumeral:term->term->form) (s:term) (t:term)) =
    (gnumeral:num->num->bool)
    ((termval:(num->num)->term->num) (v:num->num) (s:term))
    ((termval:(num->num)->term->num) (v:num->num) (t:term)) [1]
proof
  (NPAIR:num->num->num) 1 0 = 3 [2] by REWRITE_TAC [NPAIR; ARITH];
  ((gterm:term->num) o (numeral:num->term)) 0 = 3 /\
  (!(n:num).
       ((gterm:term->num) o (numeral:num->term))
       ((SUC:num->num) (n:num)) =
       (\(a:num) (b:num). (NPAIR:num->num->num) 2 (a:num))
       (((gterm:term->num) o (numeral:num->term)) (n:num))
       (n:num)) [3]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [gterm; numeral; o_THM])),2;
  (!(x:num) (y:num).
       (RTC:(num->num->bool)->num->num->bool)
       (\(x:num) (y:num).
            ?(n:num) (r:num).
                (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                (y:num) =
                (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                ((\(a:num) (b:num). (NPAIR:num->num->num) 2 (a:num))
                 (r:num)
                (n:num)))
       ((NPAIR:num->num->num) 0 3)
       ((NPAIR:num->num->num) (x:num) (y:num)) =
       ((gterm:term->num) o (numeral:num->term)) (x:num) =
       (y:num))
  ==> (!(v:num->num) (s:term) (t:term).
           (RTC:(num->num->bool)->num->num->bool)
           (\(a:num) (b:num).
                ?(x:num) (y:num).
                    (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
                    (b:num) =
                    (NPAIR:num->num->num) ((SUC:num->num) (x:num))
                    ((NPAIR:num->num->num) 2 (y:num)))
           ((NPAIR:num->num->num) 0 3)
           ((NPAIR:num->num->num)
            ((termval:(num->num)->term->num) (v:num->num) (s:term))
           ((termval:(num->num)->term->num) (v:num->num) (t:term))) =
           (gnumeral:num->num->bool)
           ((termval:(num->num)->term->num) (v:num->num) (s:term))
           ((termval:(num->num)->term->num) (v:num->num) (t:term))) [4]
    from MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC [gnumeral; o_THM])));
  (((gterm:term->num) o (numeral:num->term)) 0 = 3 /\
   (!(n:num).
        ((gterm:term->num) o (numeral:num->term))
        ((SUC:num->num) (n:num)) =
        (\(a:num) (b:num). (NPAIR:num->num->num) 2 (a:num))
        (((gterm:term->num) o (numeral:num->term)) (n:num))
        (n:num))
   ==> (!(x:num) (y:num).
            (RTC:(num->num->bool)->num->num->bool)
            (\(x:num) (y:num).
                 ?(n:num) (r:num).
                     (x:num) = (NPAIR:num->num->num) (n:num) (r:num) /\
                     (y:num) =
                     (NPAIR:num->num->num) ((SUC:num->num) (n:num))
                     ((\(a:num) (b:num).
                           (NPAIR:num->num->num) 2 (a:num))
                      (r:num)
                     (n:num)))
            ((NPAIR:num->num->num) 0 3)
            ((NPAIR:num->num->num) (x:num) (y:num)) =
            ((gterm:term->num) o (numeral:num->term)) (x:num) =
            (y:num)))
  ==> (!(v:num->num) (s:term) (t:term).
           (RTC:(num->num->bool)->num->num->bool)
           (\(a:num) (b:num).
                ?(x:num) (y:num).
                    (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
                    (b:num) =
                    (NPAIR:num->num->num) ((SUC:num->num) (x:num))
                    ((NPAIR:num->num->num) 2 (y:num)))
           ((NPAIR:num->num->num) 0 3)
           ((NPAIR:num->num->num)
            ((termval:(num->num)->term->num) (v:num->num) (s:term))
           ((termval:(num->num)->term->num) (v:num->num) (t:term))) =
           (gnumeral:num->num->bool)
           ((termval:(num->num)->term->num) (v:num->num) (s:term))
           ((termval:(num->num)->term->num) (v:num->num) (t:term))) [5]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC)),3,4;
  !(v:num->num) (s:term) (t:term).
      (RTC:(num->num->bool)->num->num->bool)
      (\(a:num) (b:num).
           ?(x:num) (y:num).
               (a:num) = (NPAIR:num->num->num) (x:num) (y:num) /\
               (b:num) =
               (NPAIR:num->num->num) ((SUC:num->num) (x:num))
               ((NPAIR:num->num->num) 2 (y:num)))
      ((NPAIR:num->num->num) 0 3)
      ((NPAIR:num->num->num)
       ((termval:(num->num)->term->num) (v:num->num) (s:term))
      ((termval:(num->num)->term->num) (v:num->num) (t:term))) =
      (gnumeral:num->num->bool)
      ((termval:(num->num)->term->num) (v:num->num) (s:term))
      ((termval:(num->num)->term->num) (v:num->num) (t:term)) [6] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (INST
     [((parse_term "(gterm o numeral)"), (parse_term "fn:num->num"));
     ((parse_term "3"), (parse_term "e:num"));
     ((parse_term "\\a:num b:num. NPAIR 2 a"),
       (parse_term "f:num->num->num"))] PRIMREC_SIGMA)),5;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :bool->bool->bool)
          ((((RTC :(num->num->bool)->num->num->bool)
             (\(a :num).
              (\(b :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (a :num))
                      (((NPAIR :num->num->num) (x :num)) (y :num))))
                    ((((=) :num->num->bool) (b :num))
                     (((NPAIR :num->num->num)
                       ((SUC :num->num) (x :num)))
                      (((NPAIR :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (y :num))))))))))))
            (((NPAIR :num->num->num)
              (((termval :(num->num)->term->num)
                ((((o) :(term->num)->(num->term)->num->num)
                  ((termval :(num->num)->term->num) (v :num->num)))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num) (_0 :num))) (s :term))
                  (((((|->) :num->term->(num->term)->num->term)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (t :term)) (V :num->term))))) (Z :term)))
             ((NUMERAL :num->num)
              ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((NPAIR :num->num->num)
             (((termval :(num->num)->term->num)
               ((((o) :(term->num)->(num->term)->num->num)
                 ((termval :(num->num)->term->num) (v :num->num)))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) (_0 :num))) (s :term))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (t :term)) (V :num->term)))))
              ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))
            (((termval :(num->num)->term->num)
              ((((o) :(term->num)->(num->term)->num->num)
                ((termval :(num->num)->term->num) (v :num->num)))
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) (_0 :num))) (s :term))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (t :term)) (V :num->term)))))
             ((V :num->term)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((gnumeral :num->num->bool)
           (((termval :(num->num)->term->num) (v :num->num)) (s :term)))
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termval; ARITH_EQ; o_THM; valmod]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [arith_gnumeral;
  holds;
  HOLDS_FORMSUBST;
  ARITH_GNUMERAL1';
  ARITH_PAIR;
  TERMVAL_NUMERAL]),7;
|miz}));;

let FV_GNUMERAL = Miz3_inline.prove
 (`!s t. FV(arith_gnumeral s t) =  FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/tarski.ml:196:4:FV_GNUMERAL:0", {miz|!(s:term) (t:term).
    (FV:form->num->bool)
    ((arith_gnumeral:term->term->form) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1]
proof
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((=) :(num->bool)->(num->bool)->bool)
        ((FV :form->num->bool)
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term)
              ((NUMERAL :num->num) (_0 :num))) (s :term))
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (t :term)) (V :num->term))))
          (((arith_gnumeral1' :term->term->form)
            (((arith_pair :term->term->term) (Z :term))
             ((numeral :num->term)
              ((NUMERAL :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((arith_pair :term->term->term)
             ((V :num->term) ((NUMERAL :num->num) (_0 :num))))
            ((V :num->term)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((FVT :term->num->bool) (s :term)))
        ((FVT :term->num->bool) (t :term)))))))) [2]
    by FV_TAC [FV_GNUMERAL1'; FVT_PAIR; FVT_NUMERAL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arith_gnumeral]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Diagonal substitution.                                                    *)
(* ------------------------------------------------------------------------- *)

let qdiag = new_definition
  `qdiag x q = qsubst (x,numeral(gform q)) q`;;

let arith_qdiag = new_definition
  `arith_qdiag x s t =
        formsubst ((1 |-> s) ((2 |-> t) V))
        (?? 3
           (arith_gnumeral (V 1) (V 3) &&
            arith_pair (numeral 10)  (arith_pair (numeral(number x))
                                                 (arith_pair (numeral 5)
              (arith_pair (arith_pair (numeral 1)
       (arith_pair (arith_pair (numeral 0) (numeral(number x))) (V 3)))
                   (V 1)))) ===
        V 2))`;;

let QDIAG_FV = Miz3_inline.prove
 (`FV(qdiag x q) = FV(q) DELETE x`,
  ("@binding:Arithmetic/tarski.ml:220:4:QDIAG_FV:0", {miz|parameter q be form;
parameter x be num;
(FV:form->num->bool) ((qdiag:num->form->form) (x:num) (q:form)) =
(FV:form->num->bool) (q:form) DELETE (x:num) [1] by REWRITE_TAC [qdiag; FV_QSUBST; FVT_NUMERAL; UNION_EMPTY];
|miz}));;

let HOLDS_QDIAG = Miz3_inline.prove
 (`!v x q. holds v (qdiag x q) = holds ((x |-> gform q) v) q`,
  ("@binding:Arithmetic/tarski.ml:224:4:HOLDS_QDIAG:0", {miz|(((!) :((num->num)->bool)->bool)
 (\(v :num->num).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((=) :bool->bool->bool)
        (((holds :(num->num)->form->bool) (v :num->num))
         (((qdiag :num->form->form) (x :num)) (q :form))))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num) (q :form))) (v :num->num))) (q :form))))))))) [1] by SIMP_TAC [qdiag; HOLDS_QSUBST; FVT_NUMERAL; NOT_IN_EMPTY; TERMVAL_NUMERAL];
|miz}));;

let ARITH_QDIAG = Miz3_inline.prove
 (`(termval v s = gform p)
   ==> (holds v (arith_qdiag x s t) <=> (termval v t = gform(qdiag x p)))`,
  ("@binding:Arithmetic/tarski.ml:228:4:ARITH_QDIAG:0", {miz|parameter s t be term;
parameter v be num->num;
parameter x be num;
parameter p be form;
(termval:(num->num)->term->num) (v:num->num) (s:term) =
(gform:form->num) (p:form)
==> (holds:(num->num)->form->bool) (v:num->num)
    ((arith_qdiag:num->term->term->form) (x:num) (s:term) (t:term)) =
    (termval:(num->num)->term->num) (v:num->num) (t:term) =
    (gform:form->num) ((qdiag:num->form->form) (x:num) (p:form)) [1]
proof
  assume (termval:(num->num)->term->num) (v:num->num) (s:term) =
         (gform:form->num) (p:form) [2];
  (?(a:num).
       (gterm:term->num)
       ((numeral:num->term) ((gform:form->num) (p:form))) =
       (a:num) /\
       (NPAIR:num->num->num) 10
       ((NPAIR:num->num->num) ((number:num->num) (x:num))
       ((NPAIR:num->num->num) 5
       ((NPAIR:num->num->num)
        ((NPAIR:num->num->num) 1
        ((NPAIR:num->num->num)
         ((NPAIR:num->num->num) 0 ((number:num->num) (x:num)))
        (a:num)))
       ((gform:form->num) (p:form))))) =
       (termval:(num->num)->term->num) (v:num->num) (t:term)) =
  (termval:(num->num)->term->num) (v:num->num) (t:term) =
  (NPAIR:num->num->num) 10
  ((NPAIR:num->num->num) ((number:num->num) (x:num))
  ((NPAIR:num->num->num) 5
  ((NPAIR:num->num->num)
   ((NPAIR:num->num->num) 1
   ((NPAIR:num->num->num)
    ((NPAIR:num->num->num) 0 ((number:num->num) (x:num)))
   ((gterm:term->num)
   ((numeral:num->term) ((gform:form->num) (p:form))))))
  ((gform:form->num) (p:form))))) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
  ((((=) :bool->bool->bool)
    (((?) :(num->bool)->bool)
     (\(a :num).
      ((((/\) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((gterm :term->num)
           ((numeral :num->term)
            ((((((|->) :num->num->(num->num)->num->num)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (a :num))
              ((((o) :(term->num)->(num->term)->num->num)
                ((termval :(num->num)->term->num) (v :num->num)))
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (s :term))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (t :term)) (V :num->term)))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((((|->) :num->num->(num->num)->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (a :num))
           ((((o) :(term->num)->(num->term)->num->num)
             ((termval :(num->num)->term->num) (v :num->num)))
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (s :term))
             (((((|->) :num->term->(num->term)->num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (t :term)) (V :num->term)))))
          ((NUMERAL :num->num)
           ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((=) :num->num->bool)
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (((NPAIR :num->num->num) ((number :num->num) (x :num)))
           (((NPAIR :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((NPAIR :num->num->num)
              (((NPAIR :num->num->num)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (((NPAIR :num->num->num)
                 (((NPAIR :num->num->num)
                   ((NUMERAL :num->num) (_0 :num)))
                  ((number :num->num) (x :num))))
                ((((((|->) :num->num->(num->num)->num->num)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (a :num))
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :term))
                    (((((|->) :num->term->(num->term)->num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (t :term)) (V :num->term)))))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((((|->) :num->num->(num->num)->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                (a :num))
               ((((o) :(term->num)->(num->term)->num->num)
                 ((termval :(num->num)->term->num) (v :num->num)))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (s :term))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (t :term)) (V :num->term)))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
        ((((((|->) :num->num->(num->num)->num->num)
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (a :num))
          ((((o) :(term->num)->(num->term)->num->num)
            ((termval :(num->num)->term->num) (v :num->num)))
           (((((|->) :num->term->(num->term)->num->term)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (s :term))
            (((((|->) :num->term->(num->term)->num->term)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
              (t :term)) (V :num->term)))))
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
   ((((=) :num->num->bool)
     (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
    (((NPAIR :num->num->num)
      ((NUMERAL :num->num)
       ((BIT0 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
     (((NPAIR :num->num->num) ((number :num->num) (x :num)))
      (((NPAIR :num->num->num)
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((NPAIR :num->num->num)
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (((NPAIR :num->num->num)
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((number :num->num) (x :num))))
           ((gterm :term->num)
            ((numeral :num->term) ((gform :form->num) (p :form)))))))
        ((gform :form->num) (p :form)))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [o_DEF; valmod; ARITH_EQ; termval]),2,3;
  ((((=) :bool->bool->bool)
    (((holds :(num->num)->form->bool) (v :num->num))
     (((formsubst :(num->term)->form->form)
       (((((|->) :num->term->(num->term)->num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         (s :term))
        (((((|->) :num->term->(num->term)->num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (t :term)) (V :num->term))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((&&) :form->form->form)
         (((arith_gnumeral :term->term->form)
           ((V :num->term)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((===) :term->term->form)
          (((arith_pair :term->term->term)
            ((numeral :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           (((arith_pair :term->term->term)
             ((numeral :num->term) ((number :num->num) (x :num))))
            (((arith_pair :term->term->term)
              ((numeral :num->term)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((arith_pair :term->term->term)
               (((arith_pair :term->term->term)
                 ((numeral :num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (((arith_pair :term->term->term)
                  (((arith_pair :term->term->term)
                    ((numeral :num->term)
                     ((NUMERAL :num->num) (_0 :num))))
                   ((numeral :num->term) ((number :num->num) (x :num)))))
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              ((V :num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
   ((((=) :num->num->bool)
     (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
    (((NPAIR :num->num->num)
      ((NUMERAL :num->num)
       ((BIT0 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
     (((NPAIR :num->num->num) ((number :num->num) (x :num)))
      (((NPAIR :num->num->num)
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((NPAIR :num->num->num)
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (((NPAIR :num->num->num)
            (((NPAIR :num->num->num) ((NUMERAL :num->num) (_0 :num)))
             ((number :num->num) (x :num))))
           ((gterm :term->num)
            ((numeral :num->term) ((gform :form->num) (p :form)))))))
        ((gform :form->num) (p :form)))))))) [5] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC
  [HOLDS_FORMSUBST;
  holds;
  termval;
  TERMVAL_NUMERAL;
  gnumeral;
  ARITH_GNUMERAL;
  ARITH_PAIR]),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [qdiag; qsubst; arith_qdiag; gform; gterm]),2,5;
|miz}));;

let FV_QDIAG = Miz3_inline.prove
 (`!x s t. FV(arith_qdiag x s t) = FVT(s) UNION FVT(t)`,
  ("@binding:Arithmetic/tarski.ml:237:4:FV_QDIAG:0", {miz|!(x:num) (s:term) (t:term).
    (FV:form->num->bool)
    ((arith_qdiag:num->term->term->form) (x:num) (s:term) (t:term)) =
    (FVT:term->num->bool) (s:term) UNION (FVT:term->num->bool) (t:term) [1]
proof
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FVT :term->num->bool)
              ((((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (s :term))
                (((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (t :term)) (V :num->term)))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool)
             ((((((|->) :num->term->(num->term)->num->term)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (s :term))
               (((((|->) :num->term->(num->term)->num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (t :term)) (V :num->term)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((\/) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (s :term))))
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FVT :term->num->bool) (t :term))))))))))) [2]
    by REWRITE_TAC [valmod; ARITH_EQ; DISJ_ACI];
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((\/) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool)
                 ((((((|->) :num->term->(num->term)->num->term)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (s :term))
                   (((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (t :term)) (V :num->term))) (y :num))))))
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool) (y :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (y :num))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool)
                  ((((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (s :term))
                    (((((|->) :num->term->(num->term)->num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                      (t :term)) (V :num->term))) (y :num))))))
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool)
                 ((((((|->) :num->term->(num->term)->num->term)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (s :term))
                   (((((|->) :num->term->(num->term)->num->term)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (t :term)) (V :num->term))) (y :num))))))))))
         ((((\/) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (s :term))))
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FVT :term->num->bool) (t :term))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_OR_THM; GSYM CONJ_ASSOC; UNWIND_THM2; ARITH_EQ]),2;
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((\/) :bool->bool->bool)
                   ((((=) :num->num->bool) (y :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((((=) :num->num->bool) (y :num))
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (((~) :bool->bool)
                ((((=) :num->num->bool) (y :num))
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FVT :term->num->bool)
               ((((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (s :term))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (t :term)) (V :num->term))) (y :num))))))))
         ((((\/) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (s :term))))
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FVT :term->num->bool) (t :term))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3;
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(y :num).
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (y :num))
               ((((DELETE) :(num->bool)->num->num->bool)
                 ((((UNION) :(num->bool)->(num->bool)->num->bool)
                   ((((UNION) :(num->bool)->(num->bool)->num->bool)
                     ((((INSERT) :num->(num->bool)->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      (EMPTY :num->bool)))
                    ((((INSERT) :num->(num->bool)->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (EMPTY :num->bool))))
                  ((((UNION) :(num->bool)->(num->bool)->num->bool)
                    ((((UNION) :(num->bool)->(num->bool)->num->bool)
                      ((((INSERT) :num->(num->bool)->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       (EMPTY :num->bool)))
                     ((((INSERT) :num->(num->bool)->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      (EMPTY :num->bool))))
                   ((((INSERT) :num->(num->bool)->num->bool)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (EMPTY :num->bool)))))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FVT :term->num->bool)
               ((((((|->) :num->term->(num->term)->num->term)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (s :term))
                 (((((|->) :num->term->(num->term)->num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (t :term)) (V :num->term))) (y :num))))))))
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((((UNION) :(num->bool)->(num->bool)->num->bool)
            ((FVT :term->num->bool) (s :term)))
           ((FVT :term->num->bool) (t :term))))))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DISJ_ACI; IN_DELETE; IN_UNION; IN_SING]),4;
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((=) :(num->bool)->(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(x' :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((DELETE) :(num->bool)->num->num->bool)
                     ((((UNION) :(num->bool)->(num->bool)->num->bool)
                       ((((UNION) :(num->bool)->(num->bool)->num->bool)
                         ((((INSERT) :num->(num->bool)->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          (EMPTY :num->bool)))
                        ((((INSERT) :num->(num->bool)->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))
                         (EMPTY :num->bool))))
                      ((((UNION) :(num->bool)->(num->bool)->num->bool)
                        ((((UNION) :(num->bool)->(num->bool)->num->bool)
                          ((((INSERT) :num->(num->bool)->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (EMPTY :num->bool)))
                         ((((INSERT) :num->(num->bool)->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          (EMPTY :num->bool))))
                       ((((INSERT) :num->(num->bool)->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        (EMPTY :num->bool)))))
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((IN) :num->(num->bool)->bool) (x' :num))
                  ((FVT :term->num->bool)
                   ((((((|->) :num->term->(num->term)->num->term)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (s :term))
                     (((((|->) :num->term->(num->term)->num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (t :term))
                      (V :num->term))) (y :num)))))))) (x' :num)))))))
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((FVT :term->num->bool) (s :term)))
        ((FVT :term->num->bool) (t :term)))))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [arith_qdiag;
  FORMSUBST_FV;
  FV;
  FV_GNUMERAL;
  FVT_PAIR;
  UNION_EMPTY;
  FVT_NUMERAL;
  FVT;
  TERMSUBST_FVT]),6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence diagonalization of a predicate.                                     *)
(* ------------------------------------------------------------------------- *)

let diagonalize = new_definition
  `diagonalize x q =
        let y = VARIANT(x INSERT FV(q)) in
        ??y (arith_qdiag x (V x) (V y) && formsubst ((x |-> V y) V) q)`;;

let FV_DIAGONALIZE = Miz3_inline.prove
 (`!x q. FV(diagonalize x q) = x INSERT (FV q)`,
  ("@binding:Arithmetic/tarski.ml:256:4:FV_DIAGONALIZE:0", {miz|!(x:num) (q:form).
    (FV:form->num->bool)
    ((diagonalize:num->form->form) (x:num) (q:form)) =
    (x:num) INSERT (FV:form->num->bool) (q:form) [1]
proof
  let x be num;
  let q be form;
  (((!) :(num->bool)->bool)
   (\(y :num).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((VARIANT :(num->bool)->num)
         ((((INSERT) :num->(num->bool)->num->bool) (x :num))
          ((FV :form->num->bool) (q :form))))) (y :num)))
     ((((=) :(num->bool)->(num->bool)->bool)
       ((FV :form->num->bool)
        (((?? :num->form->form) (y :num))
         ((((&&) :form->form->form)
           ((((arith_qdiag :num->term->term->form) (x :num))
             ((V :num->term) (x :num))) ((V :num->term) (y :num))))
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term) (x :num))
              ((V :num->term) (y :num))) (V :num->term))) (q :form))))))
      ((((INSERT) :num->(num->bool)->num->bool) (x :num))
       ((FV :form->num->bool) (q :form))))))) [2]
  proof
    let y be num;
    assume (VARIANT:(num->bool)->num)
           ((x:num) INSERT (FV:form->num->bool) (q:form)) =
           (y:num) [3];
    (((!) :(num->bool)->bool)
     (\(u :num).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((=) :num->num->bool) (u :num)) (x :num)))
             ((((=) :num->num->bool) (u :num)) (y :num))))
           (((?) :(num->bool)->bool)
            (\(y' :num).
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y' :num))
                ((FV :form->num->bool) (q :form))))
              ((((IN) :num->(num->bool)->bool) (u :num))
               ((FVT :term->num->bool)
                ((((((|->) :num->term->(num->term)->num->term)
                    (x :num)) ((V :num->term) (y :num)))
                  (V :num->term)) (y' :num)))))))))
         (((~) :bool->bool)
          ((((=) :num->num->bool) (u :num)) (y :num)))))
       ((((\/) :bool->bool->bool)
         ((((=) :num->num->bool) (u :num)) (x :num)))
        ((((IN) :num->(num->bool)->bool) (u :num))
         ((FV :form->num->bool) (q :form))))))) [4]
    proof
      let u be num;
      ~((y:num) = (x:num)) /\
      (!(z:num).
           (z:num) IN (FV:form->num->bool) (q:form)
           ==> ~((y:num) = (z:num))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [VARIANT_FINITE; FINITE_INSERT; FV_FINITE; IN_INSERT]),3;
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(z :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (z :num))
             ((FV :form->num->bool) (q :form))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (y :num)) (z :num)))))))
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (y :num)) (x :num))))
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :num->num->bool) (u :num)) (x :num)))
               ((((=) :num->num->bool) (u :num)) (y :num))))
             (((?) :(num->bool)->bool)
              (\(y' :num).
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (y' :num))
                  ((FV :form->num->bool) (q :form))))
                ((((IN) :num->(num->bool)->bool) (u :num))
                 ((FVT :term->num->bool)
                  ((((((|->) :num->term->(num->term)->num->term)
                      (x :num)) ((V :num->term) (y :num)))
                    (V :num->term)) (y' :num)))))))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (u :num)) (y :num)))))
         ((((\/) :bool->bool->bool)
           ((((=) :num->num->bool) (u :num)) (x :num)))
          ((((IN) :num->(num->bool)->bool) (u :num))
           ((FV :form->num->bool) (q :form))))))) [6]
      proof
        assume !(z:num).
                   (z:num) IN (FV:form->num->bool) (q:form)
                   ==> ~((y:num) = (z:num)) [7];
        assume ~((y:num) = (x:num)) [8];
        ((((==>) :bool->bool->bool)
          ((((=) :num->num->bool) (u :num)) (x :num)))
         ((((=) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((\/) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :num->num->bool) (u :num)) (x :num)))
                ((((=) :num->num->bool) (u :num)) (y :num))))
              (((?) :(num->bool)->bool)
               (\(y' :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y' :num))
                   ((FV :form->num->bool) (q :form))))
                 ((((IN) :num->(num->bool)->bool) (u :num))
                  ((FVT :term->num->bool)
                   ((((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (y :num)))
                     (V :num->term)) (y' :num)))))))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (u :num)) (y :num)))))
          ((((\/) :bool->bool->bool)
            ((((=) :num->num->bool) (u :num)) (x :num)))
           ((((IN) :num->(num->bool)->bool) (u :num))
            ((FV :form->num->bool) (q :form)))))) [9]
        proof
          assume (u:num) = (x:num) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),3,8,7,10;
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (u :num)) (x :num))))
         ((((=) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((\/) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :num->num->bool) (u :num)) (x :num)))
                ((((=) :num->num->bool) (u :num)) (y :num))))
              (((?) :(num->bool)->bool)
               (\(y' :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y' :num))
                   ((FV :form->num->bool) (q :form))))
                 ((((IN) :num->(num->bool)->bool) (u :num))
                  ((FVT :term->num->bool)
                   ((((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (y :num)))
                     (V :num->term)) (y' :num)))))))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (u :num)) (y :num)))))
          ((((\/) :bool->bool->bool)
            ((((=) :num->num->bool) (u :num)) (x :num)))
           ((((IN) :num->(num->bool)->bool) (u :num))
            ((FV :form->num->bool) (q :form)))))) [11]
        proof
          assume ~((u:num) = (x:num)) [12];
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool) (u :num)) (y :num)))
           ((((=) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :num->num->bool) (u :num)) (y :num)))
                (((?) :(num->bool)->bool)
                 (\(y' :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y' :num))
                     ((FV :form->num->bool) (q :form))))
                   ((((IN) :num->(num->bool)->bool) (u :num))
                    ((FVT :term->num->bool)
                     ((((((|->) :num->term->(num->term)->num->term)
                         (x :num)) ((V :num->term) (y :num)))
                       (V :num->term)) (y' :num)))))))))
              (((~) :bool->bool)
               ((((=) :num->num->bool) (u :num)) (y :num)))))
            ((((IN) :num->(num->bool)->bool) (u :num))
             ((FV :form->num->bool) (q :form))))) [13]
          proof
            assume (u:num) = (y:num) [14];
            ~((y:num) IN (FV:form->num->bool) (q:form)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,8,7,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,12,14,15;
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (u :num)) (y :num))))
           ((((=) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :num->num->bool) (u :num)) (y :num)))
                (((?) :(num->bool)->bool)
                 (\(y' :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y' :num))
                     ((FV :form->num->bool) (q :form))))
                   ((((IN) :num->(num->bool)->bool) (u :num))
                    ((FVT :term->num->bool)
                     ((((((|->) :num->term->(num->term)->num->term)
                         (x :num)) ((V :num->term) (y :num)))
                       (V :num->term)) (y' :num)))))))))
              (((~) :bool->bool)
               ((((=) :num->num->bool) (u :num)) (y :num)))))
            ((((IN) :num->(num->bool)->bool) (u :num))
             ((FV :form->num->bool) (q :form))))) [16]
          proof
            assume ~((u:num) = (y:num)) [17];
            (?(y':num).
                 (y':num) IN (FV:form->num->bool) (q:form) /\
                 (~((y':num) = (x:num)) \/ (u:num) = (y:num)) /\
                 ((y':num) = (x:num) \/ (u:num) = (y':num))) =
            ((u:num) IN (FV:form->num->bool) (q:form)) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,8,7,12,17;
            ((((=) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(y' :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y' :num))
                   ((FV :form->num->bool) (q :form))))
                 ((((IN) :num->(num->bool)->bool) (u :num))
                  ((FVT :term->num->bool)
                   ((((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (y :num)))
                     (V :num->term)) (y' :num))))))))
             ((((IN) :num->(num->bool)->bool) (u :num))
              ((FV :form->num->bool) (q :form)))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod; COND_RAND; FVT; IN_SING; COND_EXPAND]),3,8,7,12,17,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,12,17,19;
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :num->num->bool) (u :num)) (y :num)))
               (((?) :(num->bool)->bool)
                (\(y' :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y' :num))
                    ((FV :form->num->bool) (q :form))))
                  ((((IN) :num->(num->bool)->bool) (u :num))
                   ((FVT :term->num->bool)
                    ((((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (y :num)))
                      (V :num->term)) (y' :num)))))))))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (u :num)) (y :num)))))
           ((((IN) :num->(num->bool)->bool) (u :num))
            ((FV :form->num->bool) (q :form)))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:num = y")),3,8,7,12,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,12,20;
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :num->num->bool) (u :num)) (x :num)))
               ((((=) :num->num->bool) (u :num)) (y :num))))
             (((?) :(num->bool)->bool)
              (\(y' :num).
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (y' :num))
                  ((FV :form->num->bool) (q :form))))
                ((((IN) :num->(num->bool)->bool) (u :num))
                 ((FVT :term->num->bool)
                  ((((((|->) :num->term->(num->term)->num->term)
                      (x :num)) ((V :num->term) (y :num)))
                    (V :num->term)) (y' :num)))))))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (u :num)) (y :num)))))
         ((((\/) :bool->bool->bool)
           ((((=) :num->num->bool) (u :num)) (x :num)))
          ((((IN) :num->(num->bool)->bool) (u :num))
           ((FV :form->num->bool) (q :form))))) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:num = x")),3,8,7,9,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,8,7,21;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(y = x) /\\ !z. z IN FV(q) ==> ~(y = z)")
  STRIP_ASSUME_TAC),3,5,6;
    (((!) :(num->bool)->bool)
     (\(x' :num).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((=) :num->num->bool) (x' :num)) (x :num)))
             ((((=) :num->num->bool) (x' :num)) (y :num))))
           (((?) :(num->bool)->bool)
            (\(y' :num).
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y' :num))
                ((FV :form->num->bool) (q :form))))
              ((((IN) :num->(num->bool)->bool) (x' :num))
               ((FVT :term->num->bool)
                ((((((|->) :num->term->(num->term)->num->term)
                    (x :num)) ((V :num->term) (y :num)))
                  (V :num->term)) (y' :num)))))))))
         (((~) :bool->bool)
          ((((=) :num->num->bool) (x' :num)) (y :num)))))
       ((((\/) :bool->bool->bool)
         ((((=) :num->num->bool) (x' :num)) (x :num)))
        ((((IN) :num->(num->bool)->bool) (x' :num))
         ((FV :form->num->bool) (q :form))))))) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "u:num")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [FV;
  FV_QDIAG;
  FORMSUBST_FV;
  EXTENSION;
  IN_INSERT;
  IN_DELETE;
  IN_UNION;
  IN_ELIM_THM;
  FVT;
  NOT_IN_EMPTY]),3,22;
  ((((=) :(num->bool)->(num->bool)->bool)
    ((FV :form->num->bool)
     (((LET :(num->form)->num->form)
       (\(y :num).
        ((LET_END :form->form)
         (((?? :num->form->form) (y :num))
          ((((&&) :form->form->form)
            ((((arith_qdiag :num->term->term->form) (x :num))
              ((V :num->term) (x :num))) ((V :num->term) (y :num))))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (y :num))) (V :num->term))) (q :form)))))))
      ((VARIANT :(num->bool)->num)
       ((((INSERT) :num->(num->bool)->num->bool) (x :num))
        ((FV :form->num->bool) (q :form)))))))
   ((((INSERT) :num->(num->bool)->num->bool) (x :num))
    ((FV :form->num->bool) (q :form)))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (LET_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [diagonalize]),23;
|miz}));;

let ARITH_DIAGONALIZE = Miz3_inline.prove
 (`(v x = gform p)
   ==> !q. holds v (diagonalize x q) <=> holds ((x |-> gform(qdiag x p)) v) q`,
  ("@binding:Arithmetic/tarski.ml:270:4:ARITH_DIAGONALIZE:0", {miz|parameter x be num;
parameter p be form;
parameter v be num->num;
((((==>) :bool->bool->bool)
  ((((=) :num->num->bool) ((v :num->num) (x :num)))
   ((gform :form->num) (p :form))))
 (((!) :(form->bool)->bool)
  (\(q :form).
   ((((=) :bool->bool->bool)
     (((holds :(num->num)->form->bool) (v :num->num))
      (((diagonalize :num->form->form) (x :num)) (q :form))))
    (((holds :(num->num)->form->bool)
      (((((|->) :num->num->(num->num)->num->num) (x :num))
        ((gform :form->num)
         (((qdiag :num->form->form) (x :num)) (p :form))))
       (v :num->num))) (q :form)))))) [1]
proof
  (((!) :(form->bool)->bool)
   (\(q :form).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) ((v :num->num) (x :num)))
       ((gform :form->num) (p :form))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool) (v :num->num))
        (((diagonalize :num->form->form) (x :num)) (q :form))))
      (((holds :(num->num)->form->bool)
        (((((|->) :num->num->(num->num)->num->num) (x :num))
          ((gform :form->num)
           (((qdiag :num->form->form) (x :num)) (p :form))))
         (v :num->num))) (q :form)))))) [2]
  proof
    let q be form;
    assume (v:num->num) (x:num) = (gform:form->num) (p:form) [3];
    (((!) :(num->bool)->bool)
     (\(y :num).
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((VARIANT :(num->bool)->num)
           ((((INSERT) :num->(num->bool)->num->bool) (x :num))
            ((FV :form->num->bool) (q :form))))) (y :num)))
       ((((=) :bool->bool->bool)
         (((holds :(num->num)->form->bool) (v :num->num))
          (((?? :num->form->form) (y :num))
           ((((&&) :form->form->form)
             ((((arith_qdiag :num->term->term->form) (x :num))
               ((V :num->term) (x :num))) ((V :num->term) (y :num))))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (y :num))) (V :num->term))) (q :form))))))
        (((holds :(num->num)->form->bool)
          (((((|->) :num->num->(num->num)->num->num) (x :num))
            ((gform :form->num)
             (((qdiag :num->form->form) (x :num)) (p :form))))
           (v :num->num))) (q :form)))))) [4]
    proof
      let y be num;
      assume (VARIANT:(num->bool)->num)
             ((x:num) INSERT (FV:form->num->bool) (q:form)) =
             (y:num) [5];
      (((!) :(num->bool)->bool)
       (\(a :num).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool)
            (((((|->) :num->num->(num->num)->num->num) (y :num))
              (a :num)) (v :num->num)))
           ((((arith_qdiag :num->term->term->form) (x :num))
             ((V :num->term) (x :num))) ((V :num->term) (y :num)))))
         ((((=) :num->num->bool)
           (((termval :(num->num)->term->num)
             (((((|->) :num->num->(num->num)->num->num) (y :num))
               (a :num)) (v :num->num))) ((V :num->term) (y :num))))
          ((gform :form->num)
           (((qdiag :num->form->form) (x :num)) (p :form))))))) [6]
      proof
        let a be num;
        ~((x:num) = (y:num)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [VARIANT_FINITE; FINITE_INSERT; FV_FINITE; IN_INSERT]),3,5;
        (if (x:num) = (y:num) then (a:num) else (v:num->num) (x:num)) =
        (gform:form->num) (p:form) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "~(x:num = y)") (fun th -> ASM_REWRITE_TAC [th])),3,5,7;
        ((((=) :num->num->bool)
          (((termval :(num->num)->term->num)
            (((((|->) :num->num->(num->num)->num->num) (y :num))
              (a :num)) (v :num->num))) ((V :num->term) (x :num))))
         ((gform :form->num) (p :form))) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termval; valmod]),3,5,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ARITH_QDIAG),3,5,9;
      (((!) :(num->bool)->bool)
       (\(u :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (u :num))
           ((FV :form->num->bool) (q :form))))
         ((((=) :num->num->bool)
           (((((o) :(term->num)->(num->term)->num->num)
              ((termval :(num->num)->term->num)
               (((((|->) :num->num->(num->num)->num->num) (y :num))
                 ((gform :form->num)
                  (((qdiag :num->form->form) (x :num)) (p :form))))
                (v :num->num))))
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (y :num))) (V :num->term))) (u :num)))
          ((((((|->) :num->num->(num->num)->num->num) (x :num))
             ((gform :form->num)
              (((qdiag :num->form->form) (x :num)) (p :form))))
            (v :num->num)) (u :num)))))) [10]
      proof
        let u be num;
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (u :num))
           ((FV :form->num->bool) (q :form))))
         ((((=) :num->num->bool)
           (((((o) :(term->num)->(num->term)->num->num)
              ((termval :(num->num)->term->num)
               (((((|->) :num->num->(num->num)->num->num) (y :num))
                 ((gform :form->num)
                  (((qdiag :num->form->form) (x :num)) (p :form))))
                (v :num->num))))
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (y :num))) (V :num->term))) (u :num)))
          ((((((|->) :num->num->(num->num)->num->num) (x :num))
             ((gform :form->num)
              (((qdiag :num->form->form) (x :num)) (p :form))))
            (v :num->num)) (u :num)))) [11]
        proof
          assume (u:num) IN (FV:form->num->bool) (q:form) [12];
          (u:num) = (x:num)
          ==> (termval:(num->num)->term->num)
              (\(y':num).
                   if (y':num) = (y:num)
                   then (gform:form->num)
                        ((qdiag:num->form->form) (x:num) (p:form))
                   else (v:num->num) (y':num))
              ((V:num->term) (y:num)) =
              (if (T:bool)
               then (gform:form->num)
                    ((qdiag:num->form->form) (x:num) (p:form))
               else (v:num->num) (u:num)) [13]
          proof
            assume (u:num) = (x:num) [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [termval]),3,5,12,14;
          ~((u:num) = (x:num))
          ==> (termval:(num->num)->term->num)
              (\(y':num).
                   if (y':num) = (y:num)
                   then (gform:form->num)
                        ((qdiag:num->form->form) (x:num) (p:form))
                   else (v:num->num) (y':num))
              ((V:num->term) (u:num)) =
              (if (F:bool)
               then (gform:form->num)
                    ((qdiag:num->form->form) (x:num) (p:form))
               else (v:num->num) (u:num)) [15]
          proof
            assume ~((u:num) = (x:num)) [16];
            (u:num) = (y:num)
            ==> (gform:form->num)
                ((qdiag:num->form->form) (x:num) (p:form)) =
                (v:num->num) (u:num) [17]
            proof
              assume (u:num) = (y:num) [18];
              (gform:form->num)
              ((qdiag:num->form->form) (x:num) (p:form)) =
              (v:num->num) (y:num) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [VARIANT_FINITE; FINITE_INSERT; FV_FINITE; IN_INSERT]),3,5,12,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,12,16,18,19;
            ~((u:num) = (y:num))
            ==> (v:num->num) (u:num) = (v:num->num) (u:num) [20]
            proof
              assume ~((u:num) = (y:num)) [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,5,12,16,21;
            (if (u:num) = (y:num)
             then (gform:form->num)
                  ((qdiag:num->form->form) (x:num) (p:form))
             else (v:num->num) (u:num)) =
            (v:num->num) (u:num) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),3,5,12,16,17,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [termval]),3,5,12,16,22;
          (termval:(num->num)->term->num)
          (\(y':num).
               if (y':num) = (y:num)
               then (gform:form->num)
                    ((qdiag:num->form->form) (x:num) (p:form))
               else (v:num->num) (y':num))
          (if (u:num) = (x:num)
           then (V:num->term) (y:num)
           else (V:num->term) (u:num)) =
          (if (u:num) = (x:num)
           then (gform:form->num)
                ((qdiag:num->form->form) (x:num) (p:form))
           else (v:num->num) (u:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),3,5,12,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [o_THM; termval; valmod]),3,5,12,23;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,5,11;
      (((!) :(num->bool)->bool)
       (\(x' :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (x' :num))
           ((FV :form->num->bool) (q :form))))
         ((((=) :num->num->bool)
           (((((o) :(term->num)->(num->term)->num->num)
              ((termval :(num->num)->term->num)
               (((((|->) :num->num->(num->num)->num->num) (y :num))
                 ((gform :form->num)
                  (((qdiag :num->form->form) (x :num)) (p :form))))
                (v :num->num))))
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (y :num))) (V :num->term))) (x' :num)))
          ((((((|->) :num->num->(num->num)->num->num) (x :num))
             ((gform :form->num)
              (((qdiag :num->form->form) (x :num)) (p :form))))
            (v :num->num)) (x' :num)))))) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "u:num")),3,5,10;
      ((((=) :bool->bool->bool)
        (((holds :(num->num)->form->bool)
          ((((o) :(term->num)->(num->term)->num->num)
            ((termval :(num->num)->term->num)
             (((((|->) :num->num->(num->num)->num->num) (y :num))
               ((gform :form->num)
                (((qdiag :num->form->form) (x :num)) (p :form))))
              (v :num->num))))
           (((((|->) :num->term->(num->term)->num->term) (x :num))
             ((V :num->term) (y :num))) (V :num->term)))) (q :form)))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((qdiag :num->form->form) (x :num)) (p :form))))
          (v :num->num))) (q :form))) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),3,5,24;
      ((((=) :bool->bool->bool)
        (((?) :(num->bool)->bool)
         (\(a :num).
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool)
              (((termval :(num->num)->term->num)
                (((((|->) :num->num->(num->num)->num->num) (y :num))
                  (a :num)) (v :num->num))) ((V :num->term) (y :num))))
             ((gform :form->num)
              (((qdiag :num->form->form) (x :num)) (p :form)))))
           (((holds :(num->num)->form->bool)
             (((((|->) :num->num->(num->num)->num->num) (y :num))
               (a :num)) (v :num->num)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (y :num))) (V :num->term))) (q :form)))))))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((qdiag :num->form->form) (x :num)) (p :form))))
          (v :num->num))) (q :form))) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST; termval; VALMOD_BASIC; UNWIND_THM2]),3,5,25;
      ((((=) :bool->bool->bool)
        (((?) :(num->bool)->bool)
         (\(a :num).
          ((((/\) :bool->bool->bool)
            (((holds :(num->num)->form->bool)
              (((((|->) :num->num->(num->num)->num->num) (y :num))
                (a :num)) (v :num->num)))
             ((((arith_qdiag :num->term->term->form) (x :num))
               ((V :num->term) (x :num))) ((V :num->term) (y :num)))))
           (((holds :(num->num)->form->bool)
             (((((|->) :num->num->(num->num)->num->num) (y :num))
               (a :num)) (v :num->num)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (y :num))) (V :num->term))) (q :form)))))))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((qdiag :num->form->form) (x :num)) (p :form))))
          (v :num->num))) (q :form))) [27] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a. holds ((y |-> a) v) (arith_qdiag x (V x) (V y)) <=>\n                    (termval ((y |-> a) v) (V y) = gform(qdiag x p))")
  (fun th -> REWRITE_TAC [th])),3,5,6,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [holds]),3,5,27;
    ((((=) :bool->bool->bool)
      (((holds :(num->num)->form->bool) (v :num->num))
       (((LET :(num->form)->num->form)
         (\(y :num).
          ((LET_END :form->form)
           (((?? :num->form->form) (y :num))
            ((((&&) :form->form->form)
              ((((arith_qdiag :num->term->term->form) (x :num))
                ((V :num->term) (x :num))) ((V :num->term) (y :num))))
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 ((V :num->term) (y :num))) (V :num->term))) (q :form)))))))
        ((VARIANT :(num->bool)->num)
         ((((INSERT) :num->(num->bool)->num->bool) (x :num))
          ((FV :form->num->bool) (q :form)))))))
     (((holds :(num->num)->form->bool)
       (((((|->) :num->num->(num->num)->num->num) (x :num))
         ((gform :form->num)
          (((qdiag :num->form->form) (x :num)) (p :form))))
        (v :num->num))) (q :form))) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [diagonalize]),3,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And hence the fixed point.                                                *)
(* ------------------------------------------------------------------------- *)

let fixpoint = new_definition
  `fixpoint x q = qdiag x (diagonalize x q)`;;

let FV_FIXPOINT = Miz3_inline.prove
 (`!x p. FV(fixpoint x p) = FV(p) DELETE x`,
  ("@binding:Arithmetic/tarski.ml:298:4:FV_FIXPOINT:0", {miz|!(x:num) (p:form).
    (FV:form->num->bool) ((fixpoint:num->form->form) (x:num) (p:form)) =
    (FV:form->num->bool) (p:form) DELETE (x:num) [1]
proof
  !(x:num) (p:form).
      ((x:num) INSERT (FV:form->num->bool) (p:form)) DELETE (x:num) =
      (FV:form->num->bool) (p:form) DELETE (x:num) [2] by SET_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fixpoint; FV_QDIAG; QDIAG_FV; FV_DIAGONALIZE; FVT_NUMERAL]),2;
|miz}));;

let HOLDS_FIXPOINT = Miz3_inline.prove
 (`!x p v. holds v (fixpoint x p) <=>
           holds ((x |-> gform(fixpoint x p)) v) p`,
  ("@binding:Arithmetic/tarski.ml:304:4:HOLDS_FIXPOINT:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      ((((=) :bool->bool->bool)
        (((holds :(num->num)->form->bool) (v :num->num))
         (((fixpoint :num->form->form) (x :num)) (p :form))))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((fixpoint :num->form->form) (x :num)) (p :form))))
          (v :num->num))) (p :form))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           (((fixpoint :num->form->form) (x :num)) (p :form))))
         (((holds :(num->num)->form->bool)
           (((((|->) :num->num->(num->num)->num->num) (x :num))
             ((gform :form->num)
              (((fixpoint :num->form->form) (x :num)) (p :form))))
            (v :num->num))) (p :form))))))))) [2]
  proof
    let x be num;
    let v be num->num;
    let p be form;
    ((((=) :num->num->bool)
      ((((((|->) :num->num->(num->num)->num->num) (x :num))
         ((gform :form->num)
          (((diagonalize :num->form->form) (x :num)) (p :form))))
        (v :num->num)) (x :num)))
     ((gform :form->num)
      (((diagonalize :num->form->form) (x :num)) (p :form)))) [3]
      by REWRITE_TAC [VALMOD_BASIC];
    ((((=) :bool->bool->bool)
    (((holds :(num->num)->form->bool)
    (((((|->) :num->num->(num->num)->num->num) (x :num))
      ((gform :form->num)
       (((qdiag :num->form->form) (x :num))
        (((diagonalize :num->form->form) (x :num)) (p :form)))))
     (((((|->) :num->num->(num->num)->num->num) (x :num))
       ((gform :form->num)
        (((diagonalize :num->form->form) (x :num)) (p :form))))
      (v :num->num)))) (p :form)))
    (((holds :(num->num)->form->bool)
    (((((|->) :num->num->(num->num)->num->num) (x :num))
     ((gform :form->num)
      (((qdiag :num->form->form) (x :num))
       (((diagonalize :num->form->form) (x :num)) (p :form)))))
    (v :num->num))) (p :form))) [4]
      from REWRITE_TAC [VALMOD_VALMOD_BASIC];
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((diagonalize :num->form->form) (x :num)) (p :form))))
          (v :num->num)) (x :num)))
       ((gform :form->num)
        (((diagonalize :num->form->form) (x :num)) (p :form)))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num))
           ((gform :form->num)
            (((diagonalize :num->form->form) (x :num)) (p :form))))
          (v :num->num)))
        (((diagonalize :num->form->form) (x :num)) (p :form))))
      (((holds :(num->num)->form->bool)
        (((((|->) :num->num->(num->num)->num->num) (x :num))
          ((gform :form->num)
           (((qdiag :num->form->form) (x :num))
            (((diagonalize :num->form->form) (x :num)) (p :form)))))
         (v :num->num))) (p :form)))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP ARITH_DIAGONALIZE th])),4;
    ((((=) :bool->bool->bool)
      (((holds :(num->num)->form->bool)
        (((((|->) :num->num->(num->num)->num->num) (x :num))
          ((gform :form->num)
           (((diagonalize :num->form->form) (x :num)) (p :form))))
         (v :num->num)))
       (((diagonalize :num->form->form) (x :num)) (p :form))))
     (((holds :(num->num)->form->bool)
       (((((|->) :num->num->(num->num)->num->num) (x :num))
         ((gform :form->num)
          (((qdiag :num->form->form) (x :num))
           (((diagonalize :num->form->form) (x :num)) (p :form)))))
        (v :num->num))) (p :form))) [6]
      by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "((x |-> gform(diagonalize x p)) v) x = gform (diagonalize x p)") MP_TAC),3,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [fixpoint; holds; HOLDS_QDIAG]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HOLDS_IFF_FIXPOINT = Miz3_inline.prove
 (`!x p v. holds v
        (fixpoint x p <-> qsubst (x,numeral(gform(fixpoint x p))) p)`,
  ("@binding:Arithmetic/tarski.ml:314:4:HOLDS_IFF_FIXPOINT:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((holds :(num->num)->form->bool) (v :num->num))
       ((((<->) :form->form->form)
         (((fixpoint :num->form->form) (x :num)) (p :form)))
        (((qsubst :num#term->form->form)
          ((((,) :num->term->num#term) (x :num))
           ((numeral :num->term)
            ((gform :form->num)
             (((fixpoint :num->form->form) (x :num)) (p :form))))))
         (p :form)))))))))) [1] by SIMP_TAC
  [holds;
  HOLDS_FIXPOINT;
  HOLDS_QSUBST;
  FVT_NUMERAL;
  NOT_IN_EMPTY;
  TERMVAL_NUMERAL];
|miz}));;

let CARNAP = Miz3_inline.prove
 (`!x q. ?p. (FV(p) = FV(q) DELETE x) /\
             arithtrue (p <-> qsubst (x,numeral(gform p)) q)`,
  ("@binding:Arithmetic/tarski.ml:320:4:CARNAP:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(form->bool)->bool)
   (\(q :form).
    (((?) :(form->bool)->bool)
     (\(p :form).
      ((((/\) :bool->bool->bool)
        ((((=) :(num->bool)->(num->bool)->bool)
          ((FV :form->num->bool) (p :form)))
         ((((DELETE) :(num->bool)->num->num->bool)
           ((FV :form->num->bool) (q :form))) (x :num))))
       ((arithtrue :form->bool)
        ((((<->) :form->form->form) (p :form))
         (((qsubst :num#term->form->form)
           ((((,) :num->term->num#term) (x :num))
            ((numeral :num->term) ((gform :form->num) (p :form)))))
          (q :form))))))))))) [1]
proof
  let x be num;
  let q be form;
  ((((/\) :bool->bool->bool)
    ((((=) :(num->bool)->(num->bool)->bool)
      ((FV :form->num->bool)
       (((fixpoint :num->form->form) (x :num)) (q :form))))
     ((((DELETE) :(num->bool)->num->num->bool)
       ((FV :form->num->bool) (q :form))) (x :num))))
   ((arithtrue :form->bool)
    ((((<->) :form->form->form)
      (((fixpoint :num->form->form) (x :num)) (q :form)))
     (((qsubst :num#term->form->form)
       ((((,) :num->term->num#term) (x :num))
        ((numeral :num->term)
         ((gform :form->num)
          (((fixpoint :num->form->form) (x :num)) (q :form))))))
      (q :form))))) [2]
    by REWRITE_TAC [arithtrue; HOLDS_IFF_FIXPOINT; FV_FIXPOINT];
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "fixpoint x q")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence Tarski's theorem on the undefinability of truth.                    *)
(* ------------------------------------------------------------------------- *)

let definable_by = new_definition
  `definable_by P s <=> ?p x. P p /\ (!v. holds v p <=> (v(x)) IN s)`;;

let definable = new_definition
  `definable s <=> ?p x. !v. holds v p <=> (v(x)) IN s`;;

let TARSKI_THEOREM = Miz3_inline.prove
 (`~(definable {gform p | arithtrue p})`,
  ("@binding:Arithmetic/tarski.ml:336:4:TARSKI_THEOREM:0", {miz|~(definable:(num->bool)->bool)
 {(gform:form->num) (p:form) | (arithtrue:form->bool) (p:form)} [1]
proof
  !(p:form) (x:num).
      ~(!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            (?(p:form).
                 (arithtrue:form->bool) (p:form) /\
                 (v:num->num) (x:num) = (gform:form->num) (p:form))) [2]
  proof
    let p be form;
    let x be num;
    (!(v:num->num).
         (holds:(num->num)->form->bool) (v:num->num) (p:form) =
         (?(p:form).
              (arithtrue:form->bool) (p:form) /\
              (v:num->num) (x:num) = (gform:form->num) (p:form)))
    ==> (F:bool) [3]
    proof
      assume !(v:num->num).
                 (holds:(num->num)->form->bool) (v:num->num) (p:form) =
                 (?(p:form).
                      (arithtrue:form->bool) (p:form) /\
                      (v:num->num) (x:num) = (gform:form->num) (p:form)) [4];
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((arithtrue :form->bool)
           ((((<->) :form->form->form) (q :form))
            (((qsubst :num#term->form->form)
              ((((,) :num->term->num#term) (x :num))
               ((numeral :num->term) ((gform :form->num) (q :form)))))
             ((Not :form->form) (p :form)))))) (F :bool)))) [5]
      proof
        let q be form;
        ~(!(v:num->num).
              (holds:(num->num)->form->bool) (v:num->num) (q:form) =
              ~(?(p:form).
                    (!(v:num->num).
                         (holds:(num->num)->form->bool) (v:num->num)
                         (p:form)) /\
                    (q:form) = (p:form))) [6]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
        ~(!(v:num->num).
              (holds:(num->num)->form->bool) (v:num->num) (q:form) =
              ~(?(p:form).
                    (arithtrue:form->bool) (p:form) /\
                    (gform:form->num) (q:form) =
                    (gform:form->num) (p:form))) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [arithtrue; GFORM_INJ]),4,6;
        (((~) :bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (q :form)))
            (((~) :bool->bool)
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((/\) :bool->bool->bool)
                 ((arithtrue :form->bool) (p :form)))
                ((((=) :num->num->bool)
                  ((((((|->) :num->num->(num->num)->num->num) (x :num))
                     (((termval :(num->num)->term->num) (v :num->num))
                      ((numeral :num->term)
                       ((gform :form->num) (q :form))))) (v :num->num))
                   (x :num))) ((gform :form->num) (p :form))))))))))) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [VALMOD_BASIC; TERMVAL_NUMERAL]),4,7;
        (((~) :bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (q :form)))
            (((~) :bool->bool)
             (((holds :(num->num)->form->bool)
               (((((|->) :num->num->(num->num)->num->num) (x :num))
                 (((termval :(num->num)->term->num) (v :num->num))
                  ((numeral :num->term) ((gform :form->num) (q :form)))))
                (v :num->num))) (p :form))))))) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_ASM_REWRITE_TAC []),4,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [arithtrue; holds; HOLDS_QSUBST; FVT_NUMERAL; NOT_IN_EMPTY]),4,9;
      ((((==>) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(p' :form).
          ((((/\) :bool->bool->bool)
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FV :form->num->bool) (p' :form)))
             ((((DELETE) :(num->bool)->num->num->bool)
               ((FV :form->num->bool) ((Not :form->form) (p :form))))
              (x :num))))
           ((arithtrue :form->bool)
            ((((<->) :form->form->form) (p' :form))
             (((qsubst :num#term->form->form)
               ((((,) :num->term->num#term) (x :num))
                ((numeral :num->term) ((gform :form->num) (p' :form)))))
              ((Not :form->form) (p :form))))))))) (F :bool)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") ((o) MP_TAC CONJUNCT2))),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "x:num"; parse_term "Not p"] CARNAP)),4,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [definable; IN_ELIM_THM; NOT_EXISTS_THM]),2;
|miz}));;

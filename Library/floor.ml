(* ========================================================================= *)
(* The integer/rational-valued reals, and the "floor" and "frac" functions.  *)
(* ========================================================================= *)

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Closure theorems and other lemmas for the integer-valued reals.           *)
(* ------------------------------------------------------------------------- *)

let INTEGER_CASES = Miz3_inline.prove
 (`integer x <=> (?n. x = &n) \/ (?n. x = -- &n)`,
  ("@binding:Library/floor.ml:11:4:INTEGER_CASES:0", {miz|parameter x be real;
(integer:real->bool) (x:real) =
((?(n:num). (x:real) = (real_of_num:num->real)(n:num)) \/
 (?(n:num).
      (x:real) = (real_neg:real->real) ((real_of_num:num->real)(n:num)))) [1] by REWRITE_TAC [is_int; OR_EXISTS_THM];
|miz}));;

let REAL_ABS_INTEGER_LEMMA = Miz3_inline.prove
 (`!x. integer(x) /\ ~(x = &0) ==> &1 <= abs(x)`,
  ("@binding:Library/floor.ml:15:4:REAL_ABS_INTEGER_LEMMA:0", {miz|!(x:real).
    (integer:real->bool) (x:real) /\
    ~((x:real) = (real_of_num:num->real)0)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)) [1]
proof
  let x be real;
  (?(n:num).
       (real_abs:real->real) (x:real) = (real_of_num:num->real)(n:num))
  ==> ~((x:real) = (real_of_num:num->real)0)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)) [2]
  proof
    assume ?(n:num).
               (real_abs:real->real) (x:real) =
               (real_of_num:num->real)(n:num) [3];
    !(n:num).
        ~((real_of_num:num->real)(n:num) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(n:num)) [4]
    proof
      let n be num;
      ~((n:num) = 0) ==> 1 <= (n:num) [5] by ARITH_TAC;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_EQ; REAL_OF_NUM_LE]),5;
    ~((real_abs:real->real) (x:real) = (real_of_num:num->real)0)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (CHOOSE_THEN SUBST1_TAC)),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(x = &0) <=> (abs(x) = &0)")]),3,6;
  (?(n:num).
       (real_abs:real->real) (x:real) = (real_of_num:num->real)(n:num)) /\
  ~((x:real) = (real_of_num:num->real)0)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_abs:real->real) (x:real)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [integer]),7;
|miz}));;

let INTEGER_CLOSED = Miz3_inline.prove
 (`(!n. integer(&n)) /\
   (!x y. integer(x) /\ integer(y) ==> integer(x + y)) /\
   (!x y. integer(x) /\ integer(y) ==> integer(x - y)) /\
   (!x y. integer(x) /\ integer(y) ==> integer(x * y)) /\
   (!x r. integer(x) ==> integer(x pow r)) /\
   (!x. integer(x) ==> integer(--x)) /\
   (!x. integer(x) ==> integer(abs x)) /\
   (!x y. integer(x) /\ integer(y) ==> integer(max x y)) /\
   (!x y. integer(x) /\ integer(y) ==> integer(min x y))`,
  ("@binding:Library/floor.ml:23:4:INTEGER_CLOSED:0", {miz|(!(n:num). (integer:real->bool) ((real_of_num:num->real)(n:num))) /\
(!(x:real) (y:real).
     (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_add:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_sub:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_mul:real->real->real) (x:real) (y:real))) /\
(!(x:real) (r:num).
     (integer:real->bool) (x:real)
     ==> (integer:real->bool)
         ((real_pow:real->num->real) (x:real) (r:num))) /\
(!(x:real).
     (integer:real->bool) (x:real)
     ==> (integer:real->bool) ((real_neg:real->real) (x:real))) /\
(!(x:real).
     (integer:real->bool) (x:real)
     ==> (integer:real->bool) ((real_abs:real->real) (x:real))) /\
(!(x:real) (y:real).
     (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_max:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_min:real->real->real) (x:real) (y:real))) [1]
proof
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               (if (real_le:real->real->bool) (x:real) (y:real)
                then (y:real)
                else (x:real)) =
               (real_of_num:num->real)(n:num)) [2] by MESON_TAC [];
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               ((real_max:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(n:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_max]),2;
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               (if (real_le:real->real->bool) (x:real) (y:real)
                then (x:real)
                else (y:real)) =
               (real_of_num:num->real)(n:num)) [4] by MESON_TAC [];
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               ((real_min:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(n:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_min]),4;
  !(n:num).
      ?(n':num).
          (real_of_num:num->real)(n:num) =
          (real_of_num:num->real)(n':num) [6] by MESON_TAC [];
  !(n:num).
      ?(n':num).
          (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
          (real_of_num:num->real)(n':num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_NUM]),6;
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
               ((real_abs:real->real) (y:real)) =
               (real_of_num:num->real)(n:num)) [8]
    by MESON_TAC [REAL_OF_NUM_MUL];
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               ((real_mul:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(n:num)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_MUL]),8;
  !(x:real) (r:num).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_pow:real->num->real)
               ((real_abs:real->real) (x:real))
               (r:num) =
               (real_of_num:num->real)(n:num)) [10]
    by MESON_TAC [REAL_OF_NUM_POW];
  !(x:real) (r:num).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (r:num)) =
               (real_of_num:num->real)(n:num)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_POW]),10;
  !(x:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real) ((real_neg:real->real) (x:real)) =
               (real_of_num:num->real)(n:num)) [12]
    by REWRITE_TAC [REAL_ABS_NEG];
  !(x:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real) ((real_abs:real->real) (x:real)) =
               (real_of_num:num->real)(n:num)) [13]
    by REWRITE_TAC [REAL_ABS_ABS];
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(n:num)))
  ==> (!(x:real) (y:real).
           (?(n:num).
                (real_abs:real->real) (x:real) =
                (real_of_num:num->real)(n:num)) /\
           (?(n:num).
                (real_abs:real->real) (y:real) =
                (real_of_num:num->real)(n:num))
           ==> (?(n:num).
                    (real_abs:real->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_neg:real->real) (y:real))) =
                    (real_of_num:num->real)(n:num))) [14]
    by MESON_TAC [];
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(n:num)))
  ==> (!(x:real) (y:real).
           (?(n:num).
                (real_abs:real->real) (x:real) =
                (real_of_num:num->real)(n:num)) /\
           (?(n:num).
                (real_abs:real->real) (y:real) =
                (real_of_num:num->real)(n:num))
           ==> (?(n:num).
                    (real_abs:real->real)
                    ((real_sub:real->real->real) (x:real) (y:real)) =
                    (real_of_num:num->real)(n:num))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sub]),14;
  !(n':num) (n:num) (x:real) (y:real).
      (y:real) = (real_of_num:num->real)(n':num)
      ==> (x:real) = (real_of_num:num->real)(n:num)
      ==> (?(n:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(n:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [16]
  proof
    let n' n be num;
    let x y be real;
    assume (y:real) = (real_of_num:num->real)(n':num) [17];
    assume (x:real) = (real_of_num:num->real)(n:num) [18];
    ?(n'':num).
        (real_of_num:num->real)((n:num) + (n':num)) =
        (real_of_num:num->real)(n'':num) \/
        (real_of_num:num->real)((n:num) + (n':num)) =
        (real_neg:real->real) ((real_of_num:num->real)(n'':num)) [19]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),18,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),18,17,19;
  !(n':num) (n:num) (x:real) (y:real).
      (y:real) =
      (real_neg:real->real) ((real_of_num:num->real)(n':num))
      ==> (x:real) = (real_of_num:num->real)(n:num)
      ==> (?(n:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(n:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [20]
  proof
    let n' n be num;
    let x y be real;
    assume (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num)) [21];
    assume (x:real) = (real_of_num:num->real)(n:num) [22];
    ?(n'':num).
        (n':num) + (n'':num) = (n:num) \/
        (n'':num) + (n:num) = (n':num) [23]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_EXISTS; ADD_SYM; LE_CASES]),22,21;
    ?(n'':num).
        (real_add:real->real->real) ((real_of_num:num->real)(n':num))
        ((real_of_num:num->real)(n'':num)) =
        (real_of_num:num->real)(n:num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(n'':num))
        ((real_of_num:num->real)(n:num)) =
        (real_of_num:num->real)(n':num) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]),22,21,23;
    ?(n'':num).
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_neg:real->real) ((real_of_num:num->real)(n':num))) =
        (real_of_num:num->real)(n'':num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_neg:real->real) ((real_of_num:num->real)(n':num))) =
        (real_neg:real->real) ((real_of_num:num->real)(n'':num)) [25] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(--a + b = c) <=> (a + c = b)");
  REAL_ARITH (parse_term "(a + --b = c) <=> (b + c = a)")]),22,21,24;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),22,21,25;
  !(n':num) (n:num) (x:real) (y:real).
      (y:real) = (real_of_num:num->real)(n':num)
      ==> (x:real) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(n:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [26]
  proof
    let n' n be num;
    let x y be real;
    assume (y:real) = (real_of_num:num->real)(n':num) [27];
    assume (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [28];
    ?(n'':num).
        (n:num) + (n'':num) = (n':num) \/
        (n'':num) + (n':num) = (n:num) [29]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [LE_EXISTS; ADD_SYM; LE_CASES]),28,27;
    ?(n'':num).
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(n'':num)) =
        (real_of_num:num->real)(n':num) \/
        (real_add:real->real->real) ((real_of_num:num->real)(n'':num))
        ((real_of_num:num->real)(n':num)) =
        (real_of_num:num->real)(n:num) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]),28,27,29;
    ?(n'':num).
        (real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)(n':num)) =
        (real_of_num:num->real)(n'':num) \/
        (real_add:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(n:num)))
        ((real_of_num:num->real)(n':num)) =
        (real_neg:real->real) ((real_of_num:num->real)(n'':num)) [31] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(--a + b = c) <=> (a + c = b)");
  REAL_ARITH (parse_term "(a + --b = c) <=> (b + c = a)")]),28,27,30;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),28,27,31;
  !(n':num) (n:num) (x:real) (y:real).
      (y:real) =
      (real_neg:real->real) ((real_of_num:num->real)(n':num))
      ==> (x:real) =
          (real_neg:real->real) ((real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(n:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [32]
  proof
    let n' n be num;
    let x y be real;
    assume (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n':num)) [33];
    assume (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)) [34];
    ?(n'':num).
        (real_neg:real->real)
        ((real_of_num:num->real)((n:num) + (n':num))) =
        (real_of_num:num->real)(n'':num) \/
        (real_neg:real->real)
        ((real_of_num:num->real)((n:num) + (n':num))) =
        (real_neg:real->real) ((real_of_num:num->real)(n'':num)) [35]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),34,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_NEG_ADD; REAL_OF_NUM_ADD]),34,33,35;
  !(x:real) (y:real).
      (?(n:num).
           (x:real) = (real_of_num:num->real)(n:num) \/
           (x:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num))) /\
      (?(n:num).
           (y:real) = (real_of_num:num->real)(n:num) \/
           (y:real) =
           (real_neg:real->real) ((real_of_num:num->real)(n:num)))
      ==> (?(n:num).
               (real_add:real->real->real) (x:real) (y:real) =
               (real_of_num:num->real)(n:num) \/
               (real_add:real->real->real) (x:real) (y:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n:num))) [36]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),16,20,26,32;
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_abs:real->real)
               ((real_add:real->real->real) (x:real) (y:real)) =
               (real_of_num:num->real)(n:num)) [37] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [REAL_ARITH
     (parse_term "&0 <= a ==> ((abs(x) = a) <=> (x = a) \\/ (x = --a))");
  REAL_POS]),36;
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_max:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_min:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(n:num).
       ?(n':num).
           (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(n':num)) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_mul:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (r:num).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (r:num)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_abs:real->real) (x:real)) =
                (real_of_num:num->real)(n:num))) /\
  ((!(x:real) (y:real).
        (?(n:num).
             (real_abs:real->real) (x:real) =
             (real_of_num:num->real)(n:num)) /\
        (?(n:num).
             (real_abs:real->real) (y:real) =
             (real_of_num:num->real)(n:num))
        ==> (?(n:num).
                 (real_abs:real->real)
                 ((real_add:real->real->real) (x:real) (y:real)) =
                 (real_of_num:num->real)(n:num))) /\
   (!(x:real).
        (?(n:num).
             (real_abs:real->real) (x:real) =
             (real_of_num:num->real)(n:num))
        ==> (?(n:num).
                 (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                 (real_of_num:num->real)(n:num)))
   ==> (!(x:real) (y:real).
            (?(n:num).
                 (real_abs:real->real) (x:real) =
                 (real_of_num:num->real)(n:num)) /\
            (?(n:num).
                 (real_abs:real->real) (y:real) =
                 (real_of_num:num->real)(n:num))
            ==> (?(n:num).
                     (real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (y:real)) =
                     (real_of_num:num->real)(n:num)))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) [38]
    by MIZ3_HOL_BRANCHES [] 9 (REPEAT CONJ_TAC),3,5,7,9,11,12,13,15,37;
  (!(n:num).
       ?(n':num).
           (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(n':num)) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_add:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_sub:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_mul:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (r:num).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (r:num)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_neg:real->real) (x:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real) ((real_abs:real->real) (x:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_max:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) /\
  (!(x:real) (y:real).
       (?(n:num).
            (real_abs:real->real) (x:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n:num).
            (real_abs:real->real) (y:real) =
            (real_of_num:num->real)(n:num))
       ==> (?(n:num).
                (real_abs:real->real)
                ((real_min:real->real->real) (x:real) (y:real)) =
                (real_of_num:num->real)(n:num))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "g /\\ h /\\ x /\\ c /\\ d /\\ e /\\ f /\\ (a /\\ e ==> b) /\\ a\n    ==> x /\\ a /\\ b /\\ c /\\ d /\\ e /\\ f /\\ g /\\ h"))),38;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [integer]),39;
|miz}));;

let INTEGER_ADD = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> integer(x + y)`,
  ("@binding:Library/floor.ml:55:4:INTEGER_ADD:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (integer:real->bool)
        ((real_add:real->real->real) (x:real) (y:real)) [1] by REWRITE_TAC [INTEGER_CLOSED];
|miz}));;

let INTEGER_SUB = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> integer(x - y)`,
  ("@binding:Library/floor.ml:59:4:INTEGER_SUB:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (integer:real->bool)
        ((real_sub:real->real->real) (x:real) (y:real)) [1] by REWRITE_TAC [INTEGER_CLOSED];
|miz}));;

let INTEGER_MUL = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> integer(x * y)`,
  ("@binding:Library/floor.ml:63:4:INTEGER_MUL:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (integer:real->bool)
        ((real_mul:real->real->real) (x:real) (y:real)) [1] by REWRITE_TAC [INTEGER_CLOSED];
|miz}));;

let INTEGER_POW = Miz3_inline.prove
 (`!x n. integer(x) ==> integer(x pow n)`,
  ("@binding:Library/floor.ml:67:4:INTEGER_POW:0", {miz|!(x:real) (n:num).
    (integer:real->bool) (x:real)
    ==> (integer:real->bool)
        ((real_pow:real->num->real) (x:real) (n:num)) [1] by REWRITE_TAC [INTEGER_CLOSED];
|miz}));;

let REAL_LE_INTEGERS = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> (x <= y <=> (x = y) \/ x + &1 <= y)`,
  ("@binding:Library/floor.ml:71:4:REAL_LE_INTEGERS:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (real_le:real->real->bool) (x:real) (y:real) =
        ((x:real) = (y:real) \/
         (real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real)) [1]
proof
  !(x:real) (y:real).
      (integer:real->bool) (y:real)
      ==> (integer:real->bool) (x:real)
      ==> (real_le:real->real->bool) (x:real) (y:real) =
          ((x:real) = (y:real) \/
           (real_le:real->real->bool)
           ((real_add:real->real->real) (x:real)
           ((real_of_num:num->real)1))
           (y:real)) [2]
  proof
    let x y be real;
    assume (integer:real->bool) (y:real) [3];
    assume (integer:real->bool) (x:real) [4];
    (~((real_sub:real->real->real) (y:real) (x:real) =
       (real_of_num:num->real)0)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (y:real) (x:real))))
    ==> (real_le:real->real->bool) (x:real) (y:real) =
        ((x:real) = (y:real) \/
         (real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real)) [5] by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    ((integer:real->bool)
     ((real_sub:real->real->real) (y:real) (x:real)) /\
     ~((real_sub:real->real->real) (y:real) (x:real) =
       (real_of_num:num->real)0)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (y:real) (x:real))))
    ==> (real_le:real->real->bool) (x:real) (y:real) =
        ((x:real) = (y:real) \/
         (real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "y - x") REAL_ABS_INTEGER_LEMMA)),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_CASES_INTEGERS = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> x <= y \/ y + &1 <= x`,
  ("@binding:Library/floor.ml:77:4:REAL_LE_CASES_INTEGERS:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (real_le:real->real->bool) (x:real) (y:real) \/
        (real_le:real->real->bool)
        ((real_add:real->real->real) (y:real)
        ((real_of_num:num->real)1))
        (x:real) [1]
proof
  !(y:real) (x:real).
      (integer:real->bool) (y:real)
      ==> (integer:real->bool) (x:real)
      ==> (real_le:real->real->bool) (x:real) (y:real) \/
          (real_le:real->real->bool)
          ((real_add:real->real->real) (y:real)
          ((real_of_num:num->real)1))
          (x:real) [2]
  proof
    let y x be real;
    assume (integer:real->bool) (y:real) [3];
    assume (integer:real->bool) (x:real) [4];
    (~((real_sub:real->real->real) (y:real) (x:real) =
       (real_of_num:num->real)0)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (y:real) (x:real))))
    ==> (real_le:real->real->bool) (x:real) (y:real) \/
        (real_le:real->real->bool)
        ((real_add:real->real->real) (y:real)
        ((real_of_num:num->real)1))
        (x:real) [5] by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    ((integer:real->bool)
     ((real_sub:real->real->real) (y:real) (x:real)) /\
     ~((real_sub:real->real->real) (y:real) (x:real) =
       (real_of_num:num->real)0)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (y:real) (x:real))))
    ==> (real_le:real->real->bool) (x:real) (y:real) \/
        (real_le:real->real->bool)
        ((real_add:real->real->real) (y:real)
        ((real_of_num:num->real)1))
        (x:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "y - x") REAL_ABS_INTEGER_LEMMA)),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_LE_REVERSE_INTEGERS = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) /\ ~(y + &1 <= x) ==> x <= y`,
  ("@binding:Library/floor.ml:83:4:REAL_LE_REVERSE_INTEGERS:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\
    (integer:real->bool) (y:real) /\
    ~(real_le:real->real->bool)
     ((real_add:real->real->real) (y:real) ((real_of_num:num->real)1))
     (x:real)
    ==> (real_le:real->real->bool) (x:real) (y:real) [1] by MESON_TAC [REAL_LE_CASES_INTEGERS];
|miz}));;

let REAL_LT_INTEGERS = Miz3_inline.prove
 (`!x y. integer(x) /\ integer(y) ==> (x < y <=> x + &1 <= y)`,
  ("@binding:Library/floor.ml:87:4:REAL_LT_INTEGERS:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> (real_lt:real->real->bool) (x:real) (y:real) =
        (real_le:real->real->bool)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
        (y:real) [1] by MESON_TAC
  [REAL_NOT_LT;
  REAL_LE_CASES_INTEGERS;
  REAL_ARITH (parse_term "x + &1 <= y ==> x < y")];
|miz}));;

let REAL_EQ_INTEGERS = Miz3_inline.prove
 (`!x y. integer x /\ integer y ==> (x = y <=> abs(x - y) < &1)`,
  ("@binding:Library/floor.ml:92:4:REAL_EQ_INTEGERS:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> ((x:real) = (y:real)) =
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (y:real)))
        ((real_of_num:num->real)1) [1]
proof
  !(x:real) (y:real).
      (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
      ==> ~((real_le:real->real->bool)
            ((real_add:real->real->real) (x:real)
            ((real_of_num:num->real)1))
            (y:real) \/
            (real_le:real->real->bool)
            ((real_add:real->real->real) (y:real)
            ((real_of_num:num->real)1))
            (x:real)) =
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real)))
          ((real_of_num:num->real)1) [2] by REAL_ARITH_TAC;
  !(x:real) (y:real).
      (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
      ==> ~((real_lt:real->real->bool) (x:real) (y:real) \/
            (real_lt:real->real->bool) (y:real) (x:real)) =
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (y:real)))
          ((real_of_num:num->real)1) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_LT_INTEGERS]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x = y <=> ~(x < y \\/ y < x)")]),3;
|miz}));;

let REAL_EQ_INTEGERS_IMP = Miz3_inline.prove
 (`!x y. integer x /\ integer y /\ abs(x - y) < &1 ==> x = y`,
  ("@binding:Library/floor.ml:97:4:REAL_EQ_INTEGERS_IMP:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\
    (integer:real->bool) (y:real) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    ((real_of_num:num->real)1)
    ==> (x:real) = (y:real) [1] by SIMP_TAC [REAL_EQ_INTEGERS];
|miz}));;

let INTEGER_NEG = Miz3_inline.prove
 (`!x. integer(--x) <=> integer(x)`,
  ("@binding:Library/floor.ml:101:4:INTEGER_NEG:0", {miz|!(x:real).
    (integer:real->bool) ((real_neg:real->real) (x:real)) =
    (integer:real->bool) (x:real) [1] by MESON_TAC [INTEGER_CLOSED; REAL_NEG_NEG];
|miz}));;

let INTEGER_ABS = Miz3_inline.prove
 (`!x. integer(abs x) <=> integer(x)`,
  ("@binding:Library/floor.ml:105:4:INTEGER_ABS:0", {miz|!(x:real).
    (integer:real->bool) ((real_abs:real->real) (x:real)) =
    (integer:real->bool) (x:real) [1]
proof
  let x be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (integer:real->bool) (x:real) = (integer:real->bool) (x:real) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INTEGER_NEG]),3;
  ~(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (integer:real->bool) ((real_neg:real->real) (x:real)) =
      (integer:real->bool) (x:real) [4]
  proof
    assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [INTEGER_NEG]),5;
  (integer:real->bool)
  (if (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
   then (x:real)
   else (real_neg:real->real) (x:real)) =
  (integer:real->bool) (x:real) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),6;
|miz}));;

let INTEGER_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> (integer(x) <=> ?n. x = &n)`,
  ("@binding:Library/floor.ml:110:4:INTEGER_POS:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (integer:real->bool) (x:real) =
        (?(n:num). (x:real) = (real_of_num:num->real)(n:num)) [1] by SIMP_TAC [integer; real_abs];
|miz}));;

let NONNEGATIVE_INTEGER = Miz3_inline.prove
 (`!x. integer x /\ &0 <= x <=> ?n. x = &n`,
  ("@binding:Library/floor.ml:114:4:NONNEGATIVE_INTEGER:0", {miz|!(x:real).
    ((integer:real->bool) (x:real) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)) =
    (?(n:num). (x:real) = (real_of_num:num->real)(n:num)) [1] by MESON_TAC [INTEGER_POS; INTEGER_CLOSED; REAL_POS];
|miz}));;

let NONPOSITIVE_INTEGER = Miz3_inline.prove
 (`!x. integer x /\ x <= &0 <=> ?n. x = -- &n`,
  ("@binding:Library/floor.ml:118:4:NONPOSITIVE_INTEGER:0", {miz|!(x:real).
    ((integer:real->bool) (x:real) /\
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
    (?(n:num).
         (x:real) =
         (real_neg:real->real) ((real_of_num:num->real)(n:num))) [1]
proof
  let x be real;
  !(n:num).
      (((x:real) = (real_of_num:num->real)(n:num) \/
        (x:real) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))) /\
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
      (x:real) =
      (real_neg:real->real) ((real_of_num:num->real)(n:num)) [2]
  proof
    let n be num;
  qed by REAL_ARITH_TAC;
  (\(n:num).
       ((x:real) = (real_of_num:num->real)(n:num) \/
        (x:real) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))) /\
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
  (\(n:num).
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (?(n:num).
       ((x:real) = (real_of_num:num->real)(n:num) \/
        (x:real) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))) /\
       (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
  (?(n:num).
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
  ((?(n:num).
        (x:real) = (real_of_num:num->real)(n:num) \/
        (x:real) =
        (real_neg:real->real) ((real_of_num:num->real)(n:num))) /\
   (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
  (?(n:num).
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [LEFT_AND_EXISTS_THM; REAL_ARITH (parse_term "a + b = &0 <=> a = --b")]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [is_int]),5;
|miz}));;

let NONPOSITIVE_INTEGER_ALT = Miz3_inline.prove
 (`!x. integer x /\ x <= &0 <=> ?n. x + &n = &0`,
  ("@binding:Library/floor.ml:124:4:NONPOSITIVE_INTEGER_ALT:0", {miz|!(x:real).
    ((integer:real->bool) (x:real) /\
     (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)) =
    (?(n:num).
         (real_add:real->real->real) (x:real)
         ((real_of_num:num->real)(n:num)) =
         (real_of_num:num->real)0) [1]
proof
  let x be real;
  !(n:num).
      ((x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) =
      (real_add:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num)) =
      (real_of_num:num->real)0 [2]
  proof
    let n be num;
  qed by REAL_ARITH_TAC;
  (\(n:num).
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) =
  (\(n:num).
       (real_add:real->real->real) (x:real)
       ((real_of_num:num->real)(n:num)) =
       (real_of_num:num->real)0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (?(n:num).
       (x:real) =
       (real_neg:real->real) ((real_of_num:num->real)(n:num))) =
  (?(n:num).
       (real_add:real->real->real) (x:real)
       ((real_of_num:num->real)(n:num)) =
       (real_of_num:num->real)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NONPOSITIVE_INTEGER]),4;
|miz}));;

let INTEGER_ADD_EQ = Miz3_inline.prove
 (`(!x y. integer(x) ==> (integer(x + y) <=> integer(y))) /\
   (!x y. integer(y) ==> (integer(x + y) <=> integer(x)))`,
  ("@binding:Library/floor.ml:129:4:INTEGER_ADD_EQ:0", {miz|(!(x:real) (y:real).
     (integer:real->bool) (x:real)
     ==> (integer:real->bool)
         ((real_add:real->real->real) (x:real) (y:real)) =
         (integer:real->bool) (y:real)) /\
(!(x:real) (y:real).
     (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_add:real->real->real) (x:real) (y:real)) =
         (integer:real->bool) (x:real)) [1] by MESON_TAC [REAL_ADD_SUB; REAL_ADD_SYM; INTEGER_CLOSED];
|miz}));;

let INTEGER_SUB_EQ = Miz3_inline.prove
 (`(!x y. integer(x) ==> (integer(x - y) <=> integer(y))) /\
   (!x y. integer(y) ==> (integer(x - y) <=> integer(x)))`,
  ("@binding:Library/floor.ml:134:4:INTEGER_SUB_EQ:0", {miz|(!(x:real) (y:real).
     (integer:real->bool) (x:real)
     ==> (integer:real->bool)
         ((real_sub:real->real->real) (x:real) (y:real)) =
         (integer:real->bool) (y:real)) /\
(!(x:real) (y:real).
     (integer:real->bool) (y:real)
     ==> (integer:real->bool)
         ((real_sub:real->real->real) (x:real) (y:real)) =
         (integer:real->bool) (x:real)) [1] by MESON_TAC [REAL_SUB_ADD; REAL_NEG_SUB; INTEGER_CLOSED];
|miz}));;

let FORALL_INTEGER = Miz3_inline.prove
 (`!P. (!n. P(&n)) /\ (!x. P x ==> P(--x)) ==> !x. integer x ==> P x`,
  ("@binding:Library/floor.ml:139:4:FORALL_INTEGER:0", {miz|!(P:real->bool).
    (!(n:num). (P:real->bool) ((real_of_num:num->real)(n:num))) /\
    (!(x:real).
         (P:real->bool) (x:real)
         ==> (P:real->bool) ((real_neg:real->real) (x:real)))
    ==> (!(x:real).
             (integer:real->bool) (x:real) ==> (P:real->bool) (x:real)) [1] by MESON_TAC [INTEGER_CASES];
|miz}));;

let INTEGER_SUM = Miz3_inline.prove
 (`!f:A->real s. (!x. x IN s ==> integer(f x)) ==> integer(sum s f)`,
  ("@binding:Library/floor.ml:143:4:INTEGER_SUM:0", {miz|!(f:A->real) (s:A->bool).
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (integer:real->bool) ((f:A->real) (x:A)))
    ==> (integer:real->bool)
        ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [1]
proof
  !(s:A->bool) (f:A->real).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (integer:real->bool) ((f:A->real) (x:A)))
      ==> (integer:real->bool)
          ((sum:(A->bool)->(A->real)->real) (s:A->bool) (f:A->real)) [2]
  proof
    let s be A->bool;
    let f be A->real;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (integer:real->bool) ((f:A->real) (x:A)) [3];
    (integer:real->bool) ((real_of_num:num->real)0) /\
    (!(x:real) (y:real).
         (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
         ==> (integer:real->bool)
             ((real_add:real->real->real) (x:real) (y:real))) /\
    (!(a:A).
         (a:A) IN (s:A->bool)
         ==> (integer:real->bool) ((f:A->real) (a:A))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [INTEGER_CLOSED]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_CLOSED),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INTEGER_ABS_MUL_EQ_1 = Miz3_inline.prove
 (`!x y. integer x /\ integer y
         ==> (abs(x * y) = &1 <=> abs x = &1 /\ abs y = &1)`,
  ("@binding:Library/floor.ml:148:4:INTEGER_ABS_MUL_EQ_1:0", {miz|!(x:real) (y:real).
    (integer:real->bool) (x:real) /\ (integer:real->bool) (y:real)
    ==> ((real_abs:real->real)
         ((real_mul:real->real->real) (x:real) (y:real)) =
         (real_of_num:num->real)1) =
        ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
         (real_abs:real->real) (y:real) = (real_of_num:num->real)1) [1]
proof
  !(n':num) (n:num) (x:real) (y:real).
      (real_abs:real->real) (y:real) = (real_of_num:num->real)(n':num)
      ==> (real_abs:real->real) (x:real) =
          (real_of_num:num->real)(n:num)
      ==> ((real_abs:real->real)
           ((real_mul:real->real->real) (x:real) (y:real)) =
           (real_of_num:num->real)1) =
          ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
           (real_abs:real->real) (y:real) = (real_of_num:num->real)1) [2]
  proof
    let n' n be num;
    let x y be real;
    assume (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n':num) [3];
    assume (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num) [4];
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)(n':num)) =
     (real_of_num:num->real)1) =
    ((real_of_num:num->real)(n:num) = (real_of_num:num->real)1 /\
     (real_of_num:num->real)(n':num) = (real_of_num:num->real)1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_OF_NUM_EQ; REAL_OF_NUM_MUL; MULT_EQ_1]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_MUL]),4,3,5;
  !(x:real) (y:real).
      (?(n:num).
           (real_abs:real->real) (x:real) =
           (real_of_num:num->real)(n:num)) /\
      (?(n:num).
           (real_abs:real->real) (y:real) =
           (real_of_num:num->real)(n:num))
      ==> ((real_abs:real->real)
           ((real_mul:real->real->real) (x:real) (y:real)) =
           (real_of_num:num->real)1) =
          ((real_abs:real->real) (x:real) = (real_of_num:num->real)1 /\
           (real_abs:real->real) (y:real) = (real_of_num:num->real)1) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [integer]),6;
|miz}));;

let INTEGER_DIV = Miz3_inline.prove
 (`!m n. integer(&m / &n) <=> n = 0 \/ n divides m`,
  ("@binding:Library/floor.ml:155:4:INTEGER_DIV:0", {miz|!(m:num) (n:num).
    (integer:real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)(n:num))) =
    ((n:num) = 0 \/ (num_divides:num->num->bool) (n:num) (m:num)) [1]
proof
  !(n:num) (m:num).
      (integer:real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)(n:num))) =
      ((n:num) = 0 \/ (num_divides:num->num->bool) (n:num) (m:num)) [2]
  proof
    let n m be num;
    (n:num) = 0
    ==> (integer:real->bool)
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(n:num))) =
        ((n:num) = 0 \/ (num_divides:num->num->bool) (n:num) (m:num)) [3]
    proof
      assume (n:num) = 0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_div; REAL_INV_0; REAL_MUL_RZERO; INTEGER_CLOSED]),4;
    ~((n:num) = 0)
    ==> (integer:real->bool)
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(n:num))) =
        ((n:num) = 0 \/ (num_divides:num->num->bool) (n:num) (m:num)) [5]
    proof
      assume ~((n:num) = 0) [6];
      (?(n':num).
           (real_of_num:num->real)(m:num) =
           (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)(n':num))) =
      (?(x:num). (m:num) = (n:num) * (x:num)) [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_EQ]),6;
      (?(n':num).
           (real_div:real->real->real) ((real_of_num:num->real)(m:num))
           ((real_of_num:num->real)(n:num)) =
           (real_of_num:num->real)(n':num)) =
      (?(x:num). (m:num) = (n:num) * (x:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD (parse_term "~(n = &0) ==> (x / n = y <=> x = n * y)")]),6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_POS; REAL_POS; REAL_LE_DIV; divides]),6,8;
  qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Similar theorems for rational-valued reals.                               *)
(* ------------------------------------------------------------------------- *)

let rational = new_definition
 `rational x <=> ?m n. integer m /\ integer n /\ ~(n = &0) /\ x = m / n`;;

let RATIONAL_INTEGER = Miz3_inline.prove
 (`!x. integer x ==> rational x`,
  ("@binding:Library/floor.ml:171:4:RATIONAL_INTEGER:0", {miz|!(x:real).
    (integer:real->bool) (x:real) ==> (rational:real->bool) (x:real) [1]
proof
  let x be real;
  (integer:real->bool) (x:real) ==> (rational:real->bool) (x:real) [2]
  proof
    assume (integer:real->bool) (x:real) [3];
    ~((real_of_num:num->real)1 = (real_of_num:num->real)0) /\
    (x:real) =
    (real_div:real->real->real) (x:real) ((real_of_num:num->real)1) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_FIELD),3;
    (integer:real->bool) (x:real) /\
    (integer:real->bool) ((real_of_num:num->real)1) /\
    ~((real_of_num:num->real)1 = (real_of_num:num->real)0) /\
    (x:real) =
    (real_div:real->real->real) (x:real) ((real_of_num:num->real)1) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),3,4;
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (x:real) = (real_div:real->real->real) (m:real) (n:real) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:real"; parse_term "&1"]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [rational]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let RATIONAL_NUM = Miz3_inline.prove
 (`!n. rational(&n)`,
  ("@binding:Library/floor.ml:177:4:RATIONAL_NUM:0", {miz|!(n:num). (rational:real->bool) ((real_of_num:num->real)(n:num)) [1] by SIMP_TAC [RATIONAL_INTEGER; INTEGER_CLOSED];
|miz}));;

let RATIONAL_NEG = Miz3_inline.prove
 (`!x. rational(x) ==> rational(--x)`,
  ("@binding:Library/floor.ml:181:4:RATIONAL_NEG:0", {miz|!(x:real).
    (rational:real->bool) (x:real)
    ==> (rational:real->bool) ((real_neg:real->real) (x:real)) [1]
proof
  !(m:real) (n:real) (x:real).
      (integer:real->bool) (m:real) /\
      (integer:real->bool) (n:real) /\
      ~((n:real) = (real_of_num:num->real)0) /\
      (x:real) = (real_div:real->real->real) (m:real) (n:real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_neg:real->real) (x:real) =
               (real_div:real->real->real) (m:real) (n:real)) [2]
  proof
    let m n x be real;
    (x:real) = (real_div:real->real->real) (m:real) (n:real)
    ==> ~((n:real) = (real_of_num:num->real)0)
    ==> (integer:real->bool) (n:real)
    ==> (integer:real->bool) (m:real)
    ==> (?(m:real) (n:real).
             (integer:real->bool) (m:real) /\
             (integer:real->bool) (n:real) /\
             ~((n:real) = (real_of_num:num->real)0) /\
             (real_neg:real->real) (x:real) =
             (real_div:real->real->real) (m:real) (n:real)) [3]
    proof
      assume (x:real) = (real_div:real->real->real) (m:real) (n:real) [4];
      assume ~((n:real) = (real_of_num:num->real)0) [5];
      assume (integer:real->bool) (n:real) [6];
      assume (integer:real->bool) (m:real) [7];
      (real_neg:real->real)
      ((real_div:real->real->real) (m:real) (n:real)) =
      (real_div:real->real->real) ((real_neg:real->real) (m:real))
      (n:real) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_FIELD),7,6,5,4;
      (integer:real->bool) ((real_neg:real->real) (m:real)) /\
      (integer:real->bool) (n:real) /\
      ~((n:real) = (real_of_num:num->real)0) /\
      (real_neg:real->real) (x:real) =
      (real_div:real->real->real) ((real_neg:real->real) (m:real))
      (n:real) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),7,6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "--m:real"; parse_term "n:real"]),7,6,5,4,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(x:real) (m:real) (n:real).
      (integer:real->bool) (m:real) /\
      (integer:real->bool) (n:real) /\
      ~((n:real) = (real_of_num:num->real)0) /\
      (x:real) = (real_div:real->real->real) (m:real) (n:real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_neg:real->real) (x:real) =
               (real_div:real->real->real) (m:real) (n:real)) [10] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "x:real"; parse_term "m:real"; parse_term "n:real"]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rational; LEFT_IMP_EXISTS_THM]),10;
|miz}));;

let RATIONAL_ABS = Miz3_inline.prove
 (`!x. rational(x) ==> rational(abs x)`,
  ("@binding:Library/floor.ml:189:4:RATIONAL_ABS:0", {miz|!(x:real).
    (rational:real->bool) (x:real)
    ==> (rational:real->bool) ((real_abs:real->real) (x:real)) [1]
proof
  !(x:real).
      (rational:real->bool) (x:real)
      ==> (rational:real->bool)
          (if (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
           then (x:real)
           else (real_neg:real->real) (x:real)) [2]
    by MESON_TAC [RATIONAL_NEG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),2;
|miz}));;

let RATIONAL_INV = Miz3_inline.prove
 (`!x. rational(x) ==> rational(inv x)`,
  ("@binding:Library/floor.ml:193:4:RATIONAL_INV:0", {miz|!(x:real).
    (rational:real->bool) (x:real)
    ==> (rational:real->bool) ((real_inv:real->real) (x:real)) [1]
proof
  let x be real;
  (x:real) = (real_of_num:num->real)0
  ==> (rational:real->bool) (x:real)
  ==> (rational:real->bool) ((real_inv:real->real) (x:real)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [REAL_INV_0; RATIONAL_NUM]),3;
  ~((x:real) = (real_of_num:num->real)0)
  ==> (rational:real->bool) (x:real)
  ==> (rational:real->bool) ((real_inv:real->real) (x:real)) [4]
  proof
    assume ~((x:real) = (real_of_num:num->real)0) [5];
    !(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (x:real) = (real_div:real->real->real) (m:real) (n:real)
        ==> (?(m:real) (n:real).
                 (integer:real->bool) (m:real) /\
                 (integer:real->bool) (n:real) /\
                 ~((n:real) = (real_of_num:num->real)0) /\
                 (real_inv:real->real) (x:real) =
                 (real_div:real->real->real) (m:real) (n:real)) [6]
    proof
      let m n be real;
      (x:real) = (real_div:real->real->real) (m:real) (n:real)
      ==> ~((n:real) = (real_of_num:num->real)0)
      ==> (integer:real->bool) (n:real)
      ==> (integer:real->bool) (m:real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_inv:real->real) (x:real) =
               (real_div:real->real->real) (m:real) (n:real)) [7]
      proof
        assume (x:real) = (real_div:real->real->real) (m:real) (n:real) [8];
        assume ~((n:real) = (real_of_num:num->real)0) [9];
        assume (integer:real->bool) (n:real) [10];
        assume (integer:real->bool) (m:real) [11];
        ~((x:real) = (real_of_num:num->real)0)
        ==> (integer:real->bool) (m:real)
        ==> (integer:real->bool) (n:real)
        ==> ~((n:real) = (real_of_num:num->real)0)
        ==> (x:real) = (real_div:real->real->real) (m:real) (n:real)
        ==> ~((m:real) = (real_of_num:num->real)0) /\
            (real_inv:real->real)
            ((real_div:real->real->real) (m:real) (n:real)) =
            (real_div:real->real->real) (n:real) (m:real) [12]
          by CONV_TAC REAL_FIELD;
        ~((m:real) = (real_of_num:num->real)0) /\
        (real_inv:real->real)
        ((real_div:real->real->real) (m:real) (n:real)) =
        (real_div:real->real->real) (n:real) (m:real) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),5,11,10,9,8,12;
        (integer:real->bool) (n:real) /\
        (integer:real->bool) (m:real) /\
        ~((m:real) = (real_of_num:num->real)0) /\
        (real_inv:real->real) (x:real) =
        (real_div:real->real->real) (n:real) (m:real) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),5,11,10,9,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "n:real"; parse_term "m:real"]),5,11,10,9,8,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,7;
    (rational:real->bool) (x:real)
    ==> (rational:real->bool) ((real_inv:real->real) (x:real)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [rational; LEFT_IMP_EXISTS_THM]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_INV_0; RATIONAL_NUM]),5,15;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
|miz}));;

let RATIONAL_ADD = Miz3_inline.prove
 (`!x y. rational(x) /\ rational(y) ==> rational(x + y)`,
  ("@binding:Library/floor.ml:203:4:RATIONAL_ADD:0", {miz|!(x:real) (y:real).
    (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
    ==> (rational:real->bool)
        ((real_add:real->real->real) (x:real) (y:real)) [1]
proof
  let x y be real;
  !(m1:real) (n1:real) (m2:real) (n2:real).
      ((integer:real->bool) (m1:real) /\
       (integer:real->bool) (n1:real) /\
       ~((n1:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m1:real) (n1:real)) /\
      (integer:real->bool) (m2:real) /\
      (integer:real->bool) (n2:real) /\
      ~((n2:real) = (real_of_num:num->real)0) /\
      (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_add:real->real->real) (x:real) (y:real) =
               (real_div:real->real->real) (m:real) (n:real)) [2]
  proof
    let m1 n1 m2 n2 be real;
    (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
    ==> ~((n2:real) = (real_of_num:num->real)0)
    ==> (integer:real->bool) (n2:real)
    ==> (integer:real->bool) (m2:real)
    ==> (x:real) = (real_div:real->real->real) (m1:real) (n1:real)
    ==> ~((n1:real) = (real_of_num:num->real)0)
    ==> (integer:real->bool) (n1:real)
    ==> (integer:real->bool) (m1:real)
    ==> (?(m:real) (n:real).
             (integer:real->bool) (m:real) /\
             (integer:real->bool) (n:real) /\
             ~((n:real) = (real_of_num:num->real)0) /\
             (real_add:real->real->real) (x:real) (y:real) =
             (real_div:real->real->real) (m:real) (n:real)) [3]
    proof
      assume (y:real) = (real_div:real->real->real) (m2:real) (n2:real) [4];
      assume ~((n2:real) = (real_of_num:num->real)0) [5];
      assume (integer:real->bool) (n2:real) [6];
      assume (integer:real->bool) (m2:real) [7];
      assume (x:real) = (real_div:real->real->real) (m1:real) (n1:real) [8];
      assume ~((n1:real) = (real_of_num:num->real)0) [9];
      assume (integer:real->bool) (n1:real) [10];
      assume (integer:real->bool) (m1:real) [11];
      (integer:real->bool) (m1:real)
      ==> (integer:real->bool) (n1:real)
      ==> ~((n1:real) = (real_of_num:num->real)0)
      ==> (x:real) = (real_div:real->real->real) (m1:real) (n1:real)
      ==> (integer:real->bool) (m2:real)
      ==> (integer:real->bool) (n2:real)
      ==> ~((n2:real) = (real_of_num:num->real)0)
      ==> (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
      ==> ~((real_mul:real->real->real) (n1:real) (n2:real) =
            (real_of_num:num->real)0) /\
          (real_add:real->real->real)
          ((real_div:real->real->real) (m1:real) (n1:real))
          ((real_div:real->real->real) (m2:real) (n2:real)) =
          (real_div:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (m1:real) (n2:real))
          ((real_mul:real->real->real) (m2:real) (n1:real)))
          ((real_mul:real->real->real) (n1:real) (n2:real)) [12]
        by CONV_TAC REAL_FIELD;
      ~((real_mul:real->real->real) (n1:real) (n2:real) =
        (real_of_num:num->real)0) /\
      (real_add:real->real->real)
      ((real_div:real->real->real) (m1:real) (n1:real))
      ((real_div:real->real->real) (m2:real) (n2:real)) =
      (real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (m1:real) (n2:real))
      ((real_mul:real->real->real) (m2:real) (n1:real)))
      ((real_mul:real->real->real) (n1:real) (n2:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,9,8,7,6,5,4,12;
      (integer:real->bool)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (m1:real) (n2:real))
      ((real_mul:real->real->real) (m2:real) (n1:real))) /\
      (integer:real->bool)
      ((real_mul:real->real->real) (n1:real) (n2:real)) /\
      ~((real_mul:real->real->real) (n1:real) (n2:real) =
        (real_of_num:num->real)0) /\
      (real_add:real->real->real) (x:real) (y:real) =
      (real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (m1:real) (n2:real))
      ((real_mul:real->real->real) (m2:real) (n1:real)))
      ((real_mul:real->real->real) (n1:real) (n2:real)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),11,10,9,8,7,6,5,4,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "m1 * n2 + m2 * n1:real"; parse_term "n1 * n2:real"]),11,10,9,8,7,6,5,4,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(m:real) (n:real) (m':real) (n':real).
      ((integer:real->bool) (m:real) /\
       (integer:real->bool) (n:real) /\
       ~((n:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m:real) (n:real)) /\
      (integer:real->bool) (m':real) /\
      (integer:real->bool) (n':real) /\
      ~((n':real) = (real_of_num:num->real)0) /\
      (y:real) = (real_div:real->real->real) (m':real) (n':real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_add:real->real->real) (x:real) (y:real) =
               (real_div:real->real->real) (m:real) (n:real)) [15] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "m1:real";
  parse_term "n1:real";
  parse_term "m2:real";
  parse_term "n2:real"]),2;
  (?(m:real) (n:real).
       ((integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (x:real) = (real_div:real->real->real) (m:real) (n:real)) /\
       (?(m:real) (n:real).
            (integer:real->bool) (m:real) /\
            (integer:real->bool) (n:real) /\
            ~((n:real) = (real_of_num:num->real)0) /\
            (y:real) = (real_div:real->real->real) (m:real) (n:real)))
  ==> (?(m:real) (n:real).
           (integer:real->bool) (m:real) /\
           (integer:real->bool) (n:real) /\
           ~((n:real) = (real_of_num:num->real)0) /\
           (real_add:real->real->real) (x:real) (y:real) =
           (real_div:real->real->real) (m:real) (n:real)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rational; LEFT_AND_EXISTS_THM]),16;
|miz}));;

let RATIONAL_SUB = Miz3_inline.prove
 (`!x y. rational(x) /\ rational(y) ==> rational(x - y)`,
  ("@binding:Library/floor.ml:213:4:RATIONAL_SUB:0", {miz|!(x:real) (y:real).
    (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
    ==> (rational:real->bool)
        ((real_sub:real->real->real) (x:real) (y:real)) [1] by SIMP_TAC [real_sub; RATIONAL_NEG; RATIONAL_ADD];
|miz}));;

let RATIONAL_MUL = Miz3_inline.prove
 (`!x y. rational(x) /\ rational(y) ==> rational(x * y)`,
  ("@binding:Library/floor.ml:217:4:RATIONAL_MUL:0", {miz|!(x:real) (y:real).
    (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
    ==> (rational:real->bool)
        ((real_mul:real->real->real) (x:real) (y:real)) [1]
proof
  let x y be real;
  !(m1:real) (n1:real) (m2:real) (n2:real).
      ((integer:real->bool) (m1:real) /\
       (integer:real->bool) (n1:real) /\
       ~((n1:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m1:real) (n1:real)) /\
      (integer:real->bool) (m2:real) /\
      (integer:real->bool) (n2:real) /\
      ~((n2:real) = (real_of_num:num->real)0) /\
      (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_mul:real->real->real) (x:real) (y:real) =
               (real_div:real->real->real) (m:real) (n:real)) [2]
  proof
    let m1 n1 m2 n2 be real;
    (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
    ==> ~((n2:real) = (real_of_num:num->real)0)
    ==> (integer:real->bool) (n2:real)
    ==> (integer:real->bool) (m2:real)
    ==> (x:real) = (real_div:real->real->real) (m1:real) (n1:real)
    ==> ~((n1:real) = (real_of_num:num->real)0)
    ==> (integer:real->bool) (n1:real)
    ==> (integer:real->bool) (m1:real)
    ==> (?(m:real) (n:real).
             (integer:real->bool) (m:real) /\
             (integer:real->bool) (n:real) /\
             ~((n:real) = (real_of_num:num->real)0) /\
             (real_mul:real->real->real) (x:real) (y:real) =
             (real_div:real->real->real) (m:real) (n:real)) [3]
    proof
      assume (y:real) = (real_div:real->real->real) (m2:real) (n2:real) [4];
      assume ~((n2:real) = (real_of_num:num->real)0) [5];
      assume (integer:real->bool) (n2:real) [6];
      assume (integer:real->bool) (m2:real) [7];
      assume (x:real) = (real_div:real->real->real) (m1:real) (n1:real) [8];
      assume ~((n1:real) = (real_of_num:num->real)0) [9];
      assume (integer:real->bool) (n1:real) [10];
      assume (integer:real->bool) (m1:real) [11];
      (integer:real->bool) (m1:real)
      ==> (integer:real->bool) (n1:real)
      ==> ~((n1:real) = (real_of_num:num->real)0)
      ==> (x:real) = (real_div:real->real->real) (m1:real) (n1:real)
      ==> (integer:real->bool) (m2:real)
      ==> (integer:real->bool) (n2:real)
      ==> ~((n2:real) = (real_of_num:num->real)0)
      ==> (y:real) = (real_div:real->real->real) (m2:real) (n2:real)
      ==> ~((real_mul:real->real->real) (n1:real) (n2:real) =
            (real_of_num:num->real)0) /\
          (real_mul:real->real->real)
          ((real_div:real->real->real) (m1:real) (n1:real))
          ((real_div:real->real->real) (m2:real) (n2:real)) =
          (real_div:real->real->real)
          ((real_mul:real->real->real) (m1:real) (m2:real))
          ((real_mul:real->real->real) (n1:real) (n2:real)) [12]
        by CONV_TAC REAL_FIELD;
      ~((real_mul:real->real->real) (n1:real) (n2:real) =
        (real_of_num:num->real)0) /\
      (real_mul:real->real->real)
      ((real_div:real->real->real) (m1:real) (n1:real))
      ((real_div:real->real->real) (m2:real) (n2:real)) =
      (real_div:real->real->real)
      ((real_mul:real->real->real) (m1:real) (m2:real))
      ((real_mul:real->real->real) (n1:real) (n2:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),11,10,9,8,7,6,5,4,12;
      (integer:real->bool)
      ((real_mul:real->real->real) (m1:real) (m2:real)) /\
      (integer:real->bool)
      ((real_mul:real->real->real) (n1:real) (n2:real)) /\
      ~((real_mul:real->real->real) (n1:real) (n2:real) =
        (real_of_num:num->real)0) /\
      (real_mul:real->real->real) (x:real) (y:real) =
      (real_div:real->real->real)
      ((real_mul:real->real->real) (m1:real) (m2:real))
      ((real_mul:real->real->real) (n1:real) (n2:real)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),11,10,9,8,7,6,5,4,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "m1 * m2:real"; parse_term "n1 * n2:real"]),11,10,9,8,7,6,5,4,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(m:real) (n:real) (m':real) (n':real).
      ((integer:real->bool) (m:real) /\
       (integer:real->bool) (n:real) /\
       ~((n:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m:real) (n:real)) /\
      (integer:real->bool) (m':real) /\
      (integer:real->bool) (n':real) /\
      ~((n':real) = (real_of_num:num->real)0) /\
      (y:real) = (real_div:real->real->real) (m':real) (n':real)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (real_mul:real->real->real) (x:real) (y:real) =
               (real_div:real->real->real) (m:real) (n:real)) [15] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "m1:real";
  parse_term "n1:real";
  parse_term "m2:real";
  parse_term "n2:real"]),2;
  (?(m:real) (n:real).
       ((integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (x:real) = (real_div:real->real->real) (m:real) (n:real)) /\
       (?(m:real) (n:real).
            (integer:real->bool) (m:real) /\
            (integer:real->bool) (n:real) /\
            ~((n:real) = (real_of_num:num->real)0) /\
            (y:real) = (real_div:real->real->real) (m:real) (n:real)))
  ==> (?(m:real) (n:real).
           (integer:real->bool) (m:real) /\
           (integer:real->bool) (n:real) /\
           ~((n:real) = (real_of_num:num->real)0) /\
           (real_mul:real->real->real) (x:real) (y:real) =
           (real_div:real->real->real) (m:real) (n:real)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rational; LEFT_AND_EXISTS_THM]),16;
|miz}));;

let RATIONAL_DIV = Miz3_inline.prove
 (`!x y. rational(x) /\ rational(y) ==> rational(x / y)`,
  ("@binding:Library/floor.ml:227:4:RATIONAL_DIV:0", {miz|!(x:real) (y:real).
    (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
    ==> (rational:real->bool)
        ((real_div:real->real->real) (x:real) (y:real)) [1] by SIMP_TAC [real_div; RATIONAL_INV; RATIONAL_MUL];
|miz}));;

let RATIONAL_POW = Miz3_inline.prove
 (`!x n. rational(x) ==> rational(x pow n)`,
  ("@binding:Library/floor.ml:231:4:RATIONAL_POW:0", {miz|!(x:real) (n:num).
    (rational:real->bool) (x:real)
    ==> (rational:real->bool)
        ((real_pow:real->num->real) (x:real) (n:num)) [1]
proof
  let x be real;
  (rational:real->bool) (x:real)
  ==> (rational:real->bool) ((real_pow:real->num->real) (x:real) 0) [2]
    by ASM_SIMP_TAC [real_pow; RATIONAL_NUM; RATIONAL_MUL];
  !(n:num).
      ((rational:real->bool) (x:real)
       ==> (rational:real->bool)
           ((real_pow:real->num->real) (x:real) (n:num)))
      ==> (rational:real->bool) (x:real)
      ==> (rational:real->bool)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (rational:real->bool) (x:real)
           ==> (rational:real->bool)
               ((real_pow:real->num->real) (x:real) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [real_pow; RATIONAL_NUM; RATIONAL_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let RATIONAL_CLOSED = Miz3_inline.prove
 (`(!n. rational(&n)) /\
   (!x. integer x ==> rational x) /\
   (!x y. rational(x) /\ rational(y) ==> rational(x + y)) /\
   (!x y. rational(x) /\ rational(y) ==> rational(x - y)) /\
   (!x y. rational(x) /\ rational(y) ==> rational(x * y)) /\
   (!x y. rational(x) /\ rational(y) ==> rational(x / y)) /\
   (!x r. rational(x) ==> rational(x pow r)) /\
   (!x. rational(x) ==> rational(--x)) /\
   (!x. rational(x) ==> rational(inv x)) /\
   (!x. rational(x) ==> rational(abs x))`,
  ("@binding:Library/floor.ml:236:4:RATIONAL_CLOSED:0", {miz|(!(n:num). (rational:real->bool) ((real_of_num:num->real)(n:num))) /\
(!(x:real).
     (integer:real->bool) (x:real) ==> (rational:real->bool) (x:real)) /\
(!(x:real) (y:real).
     (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
     ==> (rational:real->bool)
         ((real_add:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
     ==> (rational:real->bool)
         ((real_sub:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
     ==> (rational:real->bool)
         ((real_mul:real->real->real) (x:real) (y:real))) /\
(!(x:real) (y:real).
     (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
     ==> (rational:real->bool)
         ((real_div:real->real->real) (x:real) (y:real))) /\
(!(x:real) (r:num).
     (rational:real->bool) (x:real)
     ==> (rational:real->bool)
         ((real_pow:real->num->real) (x:real) (r:num))) /\
(!(x:real).
     (rational:real->bool) (x:real)
     ==> (rational:real->bool) ((real_neg:real->real) (x:real))) /\
(!(x:real).
     (rational:real->bool) (x:real)
     ==> (rational:real->bool) ((real_inv:real->real) (x:real))) /\
(!(x:real).
     (rational:real->bool) (x:real)
     ==> (rational:real->bool) ((real_abs:real->real) (x:real))) [1] by SIMP_TAC
  [RATIONAL_NUM;
  RATIONAL_NEG;
  RATIONAL_ABS;
  RATIONAL_INV;
  RATIONAL_ADD;
  RATIONAL_SUB;
  RATIONAL_MUL;
  RATIONAL_DIV;
  RATIONAL_POW;
  RATIONAL_INTEGER];
|miz}));;

let RATIONAL_NEG_EQ = Miz3_inline.prove
 (`!x. rational(--x) <=> rational x`,
  ("@binding:Library/floor.ml:251:4:RATIONAL_NEG_EQ:0", {miz|!(x:real).
    (rational:real->bool) ((real_neg:real->real) (x:real)) =
    (rational:real->bool) (x:real) [1] by MESON_TAC [REAL_NEG_NEG; RATIONAL_NEG];
|miz}));;

let RATIONAL_ABS_EQ = Miz3_inline.prove
 (`!x. rational(abs x) <=> rational x`,
  ("@binding:Library/floor.ml:255:4:RATIONAL_ABS_EQ:0", {miz|!(x:real).
    (rational:real->bool) ((real_abs:real->real) (x:real)) =
    (rational:real->bool) (x:real) [1]
proof
  !(x:real).
      (rational:real->bool)
      (if (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (x:real)
       else (real_neg:real->real) (x:real)) =
      (rational:real->bool) (x:real) [2]
    by MESON_TAC [RATIONAL_NEG_EQ; RATIONAL_NUM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),2;
|miz}));;

let RATIONAL_INV_EQ = Miz3_inline.prove
 (`!x. rational(inv x) <=> rational x`,
  ("@binding:Library/floor.ml:259:4:RATIONAL_INV_EQ:0", {miz|!(x:real).
    (rational:real->bool) ((real_inv:real->real) (x:real)) =
    (rational:real->bool) (x:real) [1] by MESON_TAC [REAL_INV_INV; RATIONAL_INV];
|miz}));;

let RATIONAL_SUM = Miz3_inline.prove
 (`!s x. (!i. i IN s ==> rational(x i)) ==> rational(sum s x)`,
  ("@binding:Library/floor.ml:263:4:RATIONAL_SUM:0", {miz|!(s:?181993->bool) (x:?181993->real).
    (!(i:?181993).
         (i:?181993) IN (s:?181993->bool)
         ==> (rational:real->bool) ((x:?181993->real) (i:?181993)))
    ==> (rational:real->bool)
        ((sum:(?181993->bool)->(?181993->real)->real) (s:?181993->bool)
        (x:?181993->real)) [1]
proof
  let s be ?181993->bool;
  let x be ?181993->real;
  assume !(i:?181993).
             (i:?181993) IN (s:?181993->bool)
             ==> (rational:real->bool) ((x:?181993->real) (i:?181993)) [2];
  (rational:real->bool) ((real_of_num:num->real)0) /\
  (!(x:real) (y:real).
       (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real)
       ==> (rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))) /\
  (!(a:?181993).
       (a:?181993) IN (s:?181993->bool)
       ==> (rational:real->bool) ((x:?181993->real) (a:?181993))) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RATIONAL_CLOSED]),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_CLOSED),2,3;
|miz}));;

let RATIONAL_ALT = Miz3_inline.prove
 (`!x. rational(x) <=> ?p q. ~(q = 0) /\ abs x = &p / &q`,
  ("@binding:Library/floor.ml:268:4:RATIONAL_ALT:0", {miz|!(x:real).
    (rational:real->bool) (x:real) =
    (?(p:num) (q:num).
         ~((q:num) = 0) /\
         (real_abs:real->real) (x:real) =
         (real_div:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)(q:num))) [1]
proof
  let x be real;
  !(n:real) (m:real) (n':num) (n'':num).
      (x:real) = (real_div:real->real->real) (m:real) (n:real)
      ==> ~((n:real) = (real_of_num:num->real)0)
      ==> (real_abs:real->real) (n:real) =
          (real_of_num:num->real)(n':num)
      ==> (real_abs:real->real) (m:real) =
          (real_of_num:num->real)(n'':num)
      ==> (?(p:num) (q:num).
               ~((q:num) = 0) /\
               (real_abs:real->real) (x:real) =
               (real_div:real->real->real)
               ((real_of_num:num->real)(p:num))
               ((real_of_num:num->real)(q:num))) [2]
  proof
    let n m be real;
    let n' n be num;
    assume (x:real) = (real_div:real->real->real) (m:real) (n:real) [3];
    assume ~((n:real) = (real_of_num:num->real)0) [4];
    assume (real_abs:real->real) (n:real) =
           (real_of_num:num->real)(n':num) [5];
    assume (real_abs:real->real) (m:real) =
           (real_of_num:num->real)(n:num) [6];
    ?(p:num) (q:num).
        ~((q:num) = 0) /\
        (real_div:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(n':num)) =
        (real_div:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(q:num)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_OF_NUM_EQ; REAL_ABS_ZERO]),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_DIV]),6,5,4,3,7;
  (?(m:real) (n:real).
       (?(n:num).
            (real_abs:real->real) (m:real) =
            (real_of_num:num->real)(n:num)) /\
       (?(n':num).
            (real_abs:real->real) (n:real) =
            (real_of_num:num->real)(n':num)) /\
       ~((n:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m:real) (n:real))
  ==> (?(p:num) (q:num).
           ~((q:num) = 0) /\
           (real_abs:real->real) (x:real) =
           (real_div:real->real->real) ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (?(m:real) (n:real).
       (integer:real->bool) (m:real) /\
       (integer:real->bool) (n:real) /\
       ~((n:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m:real) (n:real))
  ==> (?(p:num) (q:num).
           ~((q:num) = 0) /\
           (real_abs:real->real) (x:real) =
           (real_div:real->real->real) ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [integer]),8;
  !(p:num) (q:num).
      (real_abs:real->real) (x:real) =
      (real_div:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_of_num:num->real)(q:num))
      ==> ~((q:num) = 0)
      ==> (?(m:real) (n:real).
               (integer:real->bool) (m:real) /\
               (integer:real->bool) (n:real) /\
               ~((n:real) = (real_of_num:num->real)0) /\
               (x:real) = (real_div:real->real->real) (m:real) (n:real)) [10]
  proof
    let p q be num;
    assume (real_abs:real->real) (x:real) =
           (real_div:real->real->real) ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)(q:num)) [11];
    assume ~((q:num) = 0) [12];
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (real_div:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(q:num)) =
        (real_div:real->real->real) (m:real) (n:real) [13]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INTEGER_CLOSED; REAL_OF_NUM_EQ]),12;
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (real_mul:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_inv:real->real) ((real_of_num:num->real)(q:num))) =
        (real_mul:real->real->real) (m:real)
        ((real_inv:real->real) (n:real)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),12,13;
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (real_div:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(p:num)))
        ((real_of_num:num->real)(q:num)) =
        (real_div:real->real->real) (m:real) (n:real) [15]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INTEGER_CLOSED; REAL_OF_NUM_EQ]),12;
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (real_mul:real->real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(p:num)))
        ((real_inv:real->real) ((real_of_num:num->real)(q:num))) =
        (real_mul:real->real->real) (m:real)
        ((real_inv:real->real) (n:real)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),12,15;
    ?(m:real) (n:real).
        (integer:real->bool) (m:real) /\
        (integer:real->bool) (n:real) /\
        ~((n:real) = (real_of_num:num->real)0) /\
        (real_neg:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(q:num))) =
        (real_div:real->real->real) (m:real) (n:real) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_div; GSYM REAL_MUL_LNEG]),12,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_X_ASSUM
  ((o) (DISJ_CASES_THEN SUBST1_TAC)
     (MATCH_MP
        (REAL_ARITH (parse_term "abs(x:real) = a ==> x = a \\/ x = --a"))))),12,11,13,17;
  (?(p:num) (q:num).
       ~((q:num) = 0) /\
       (real_abs:real->real) (x:real) =
       (real_div:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)(q:num)))
  ==> (?(m:real) (n:real).
           (integer:real->bool) (m:real) /\
           (integer:real->bool) (n:real) /\
           ~((n:real) = (real_of_num:num->real)0) /\
           (x:real) = (real_div:real->real->real) (m:real) (n:real)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),10;
  (?(m:real) (n:real).
       (integer:real->bool) (m:real) /\
       (integer:real->bool) (n:real) /\
       ~((n:real) = (real_of_num:num->real)0) /\
       (x:real) = (real_div:real->real->real) (m:real) (n:real)) =
  (?(p:num) (q:num).
       ~((q:num) = 0) /\
       (real_abs:real->real) (x:real) =
       (real_div:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)(q:num))) [19]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rational]),19;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The floor and frac functions.                                             *)
(* ------------------------------------------------------------------------- *)

let REAL_TRUNCATE_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> ?n r. &0 <= r /\ r < &1 /\ (x = &n + r)`,
  ("@binding:Library/floor.ml:283:4:REAL_TRUNCATE_POS:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num) (r:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) =
             (real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
             (r:real)) [1]
proof
  let x be real;
  assume (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [2];
  (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> (?(n:num) (r:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) =
           (real_add:real->real->real) ((real_of_num:num->real)(n:num))
           (r:real)) [3]
  proof
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1) /\
    (x:real) =
    (real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "&0"]),2,4,5;
  (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
  (!(m:num).
       (m:num) < 0
       ==> ~(real_le:real->real->bool) (x:real)
            ((real_of_num:num->real)(m:num)))
  ==> (?(n:num) (r:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) =
           (real_add:real->real->real) ((real_of_num:num->real)(n:num))
           (r:real)) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT_SUC_LE; CONJUNCT1 LT]),2,3;
  !(n:num).
      ((real_le:real->real->bool) (x:real)
       ((real_of_num:num->real)(n:num)) /\
       (!(m:num).
            (m:num) < (n:num)
            ==> ~(real_le:real->real->bool) (x:real)
                 ((real_of_num:num->real)(m:num)))
       ==> (?(n:num) (r:real).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (r:real) /\
                (real_lt:real->real->bool) (r:real)
                ((real_of_num:num->real)1) /\
                (x:real) =
                (real_add:real->real->real)
                ((real_of_num:num->real)(n:num))
                (r:real)))
      ==> (real_le:real->real->bool) (x:real)
          ((real_of_num:num->real)((SUC:num->num) (n:num))) /\
          (!(m:num).
               (m:num) < (SUC:num->num) (n:num)
               ==> ~(real_le:real->real->bool) (x:real)
                    ((real_of_num:num->real)(m:num)))
      ==> (?(n:num) (r:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (real_lt:real->real->bool) (r:real)
               ((real_of_num:num->real)1) /\
               (x:real) =
               (real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
               (r:real)) [7]
  proof
    let n be num;
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)(n:num)) /\
           (!(m:num).
                (m:num) < (n:num)
                ==> ~(real_le:real->real->bool) (x:real)
                     ((real_of_num:num->real)(m:num)))
           ==> (?(n:num) (r:real).
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (r:real) /\
                    (real_lt:real->real->bool) (r:real)
                    ((real_of_num:num->real)1) /\
                    (x:real) =
                    (real_add:real->real->real)
                    ((real_of_num:num->real)(n:num))
                    (r:real)) [8];
    (real_le:real->real->bool) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
    ==> ((n:num) <= (n:num)
         ==> ~(real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)(n:num)))
    ==> (?(n:num) (r:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) =
             (real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
             (r:real)) [9]
    proof
      assume (real_le:real->real->bool) (x:real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1)) [10];
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      (x:real)
      ==> (?(n:num) (r:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (real_lt:real->real->bool) (r:real)
               ((real_of_num:num->real)1) /\
               (x:real) =
               (real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
               (r:real)) [11]
      proof
        assume (real_lt:real->real->bool)
               ((real_of_num:num->real)(n:num))
               (x:real) [12];
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1))
        ==> (?(n:num) (r:real).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (r:real) /\
                 (real_lt:real->real->bool) (r:real)
                 ((real_of_num:num->real)1) /\
                 (x:real) =
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 (r:real)) [13]
        proof
          assume (real_lt:real->real->bool) (x:real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)1)) [14];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)(n:num))) /\
          (real_lt:real->real->bool)
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)(n:num)))
          ((real_of_num:num->real)1) /\
          (x:real) =
          (real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)(n:num))) [15]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "n:num"; parse_term "x - &n"]),12,14,15;
        (x:real) =
        (real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)
        ==> (?(n:num) (r:real).
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (r:real) /\
                 (real_lt:real->real->bool) (r:real)
                 ((real_of_num:num->real)1) /\
                 (x:real) =
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 (r:real)) [16]
        proof
          assume (x:real) =
                 (real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)1) [17];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) (x:real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))) /\
          (real_lt:real->real->bool)
          ((real_sub:real->real->real) (x:real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)1) /\
          (x:real) =
          (real_add:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))
          ((real_sub:real->real->real) (x:real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))) [18]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),12,17;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))) /\
          (real_lt:real->real->bool)
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)((SUC:num->num) (n:num))))
          ((real_of_num:num->real)1) /\
          (x:real) =
          (real_add:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))
          ((real_sub:real->real->real) (x:real)
          ((real_of_num:num->real)((SUC:num->num) (n:num)))) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_SUB; GSYM REAL_OF_NUM_SUC]),12,17,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "SUC n"; parse_term "x - &(SUC n)"]),12,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_X_ASSUM
  ((o) (DISJ_CASES_THEN STRIP_ASSUME_TAC) (REWRITE_RULE [REAL_LE_LT]))),10,12,13,16;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_REFL; REAL_NOT_LE]),10,11;
    (real_le:real->real->bool) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1)) /\
    (!(m:num).
         (m:num) <= (n:num)
         ==> ~(real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)(m:num)))
    ==> (?(n:num) (r:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) =
             (real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
             (r:real)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "n:num"))))),9;
    (real_le:real->real->bool) (x:real)
    ((real_of_num:num->real)((SUC:num->num) (n:num))) /\
    (!(m:num).
         (m:num) <= (n:num)
         ==> ~(real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)(m:num)))
    ==> (?(n:num) (r:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) =
             (real_add:real->real->real)
             ((real_of_num:num->real)(n:num))
             (r:real)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC]),20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT_SUC_LE; CONJUNCT1 LT]),2,8,21;
  !(n:num).
      (real_le:real->real->bool) (x:real)
      ((real_of_num:num->real)(n:num)) /\
      (!(m:num).
           (m:num) < (n:num)
           ==> ~(real_le:real->real->bool) (x:real)
                ((real_of_num:num->real)(m:num)))
      ==> (?(n:num) (r:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (real_lt:real->real->bool) (r:real)
               ((real_of_num:num->real)1) /\
               (x:real) =
               (real_add:real->real->real)
               ((real_of_num:num->real)(n:num))
               (r:real)) [22]
    by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),2,6,7;
  (?(n:num).
       (real_le:real->real->bool) (x:real)
       ((real_of_num:num->real)(n:num)) /\
       (!(m:num).
            (m:num) < (n:num)
            ==> ~(real_le:real->real->bool) (x:real)
                 ((real_of_num:num->real)(m:num))))
  ==> (?(n:num) (r:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) =
           (real_add:real->real->real) ((real_of_num:num->real)(n:num))
           (r:real)) [23]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,22;
  (?(n:num).
       (real_le:real->real->bool) (x:real)
       ((real_of_num:num->real)(n:num)))
  ==> (?(n:num) (r:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) =
           (real_add:real->real->real) ((real_of_num:num->real)(n:num))
           (r:real)) [24]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),2,23;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") REAL_ARCH_SIMPLE)),2,24;
|miz}));;

let REAL_TRUNCATE = Miz3_inline.prove
 (`!x. ?n r. integer(n) /\ &0 <= r /\ r < &1 /\ (x = n + r)`,
  ("@binding:Library/floor.ml:300:4:REAL_TRUNCATE:0", {miz|!(x:real).
    ?(n:real) (r:real).
        (integer:real->bool) (n:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
        (real_lt:real->real->bool) (r:real) ((real_of_num:num->real)1) /\
        (x:real) = (real_add:real->real->real) (n:real) (r:real) [1]
proof
  let x be real;
  (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> (?(n:real) (r:real).
           (integer:real->bool) (n:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) = (real_add:real->real->real) (n:real) (r:real)) [2]
  proof
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)0) [3];
    !(n:num).
        (?(n':num) (r:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (real_add:real->real->real) (x:real)
             ((real_of_num:num->real)(n:num)) =
             (real_add:real->real->real)
             ((real_of_num:num->real)(n':num))
             (r:real))
        ==> (?(n:real) (r:real).
                 (integer:real->bool) (n:real) /\
                 (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (r:real) /\
                 (real_lt:real->real->bool) (r:real)
                 ((real_of_num:num->real)1) /\
                 (x:real) =
                 (real_add:real->real->real) (n:real) (r:real)) [4]
    proof
      let n be num;
      (?(n':num) (r:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) =
           (real_add:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(n':num))
           ((real_of_num:num->real)(n:num)))
           (r:real))
      ==> (?(n:real) (r:real).
               (integer:real->bool) (n:real) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r:real) /\
               (real_lt:real->real->bool) (r:real)
               ((real_of_num:num->real)1) /\
               (x:real) = (real_add:real->real->real) (n:real) (r:real)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [integer; INTEGER_CLOSED; REAL_TRUNCATE_POS]),3;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + b = c + d) <=> (a = (c - b) + d)")]),3,5;
    (?(n:num).
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)(n:num))))
    ==> (?(n:real) (r:real).
             (integer:real->bool) (n:real) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) = (real_add:real->real->real) (n:real) (r:real)) [6] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     ((o) MP_TAC (MATCH_MP REAL_TRUNCATE_POS)))),3,4;
    (?(n:num).
         (real_le:real->real->bool) ((real_neg:real->real) (x:real))
         ((real_of_num:num->real)(n:num)))
    ==> (?(n:real) (r:real).
             (integer:real->bool) (n:real) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)1) /\
             (x:real) = (real_add:real->real->real) (n:real) (r:real)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "--a <= b <=> &0 <= a + b")]),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "--x") REAL_ARCH_SIMPLE)),3,7;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (?(n:real) (r:real).
           (integer:real->bool) (n:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r:real) /\
           (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)1) /\
           (x:real) = (real_add:real->real->real) (n:real) (r:real)) [8]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [9];
    ?(n:real) (r:real).
        (integer:real->bool) (n:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
        (real_lt:real->real->bool) (r:real) ((real_of_num:num->real)1) /\
        (x:real) = (real_add:real->real->real) (n:real) (r:real) [10]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [integer; INTEGER_CLOSED; REAL_TRUNCATE_POS]),9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,10;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPECL [parse_term "x:real"; parse_term "&0"] REAL_LE_TOTAL)),2,8;
|miz}));;

let FLOOR_FRAC =
    new_specification ["floor"; "frac"]
       (REWRITE_RULE[SKOLEM_THM] REAL_TRUNCATE);;

(* ------------------------------------------------------------------------- *)
(* Useful lemmas about floor and frac.                                       *)
(* ------------------------------------------------------------------------- *)

let FLOOR_UNIQUE = Miz3_inline.prove
 (`!x a. integer(a) /\ a <= x /\ x < a + &1 <=> (floor x = a)`,
  ("@binding:Library/floor.ml:319:4:FLOOR_UNIQUE:0", {miz|!(x:real) (a:real).
    ((integer:real->bool) (a:real) /\
     (real_le:real->real->bool) (a:real) (x:real) /\
     (real_lt:real->real->bool) (x:real)
     ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))) =
    (floor:real->real) (x:real) =
    (a:real) [1]
proof
  let x a be real;
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))
  ==> (real_le:real->real->bool) (a:real) (x:real)
  ==> (integer:real->bool) (a:real)
  ==> (floor:real->real) (x:real) = (a:real) [2]
  proof
    assume (real_lt:real->real->bool) (x:real)
           ((real_add:real->real->real) (a:real)
           ((real_of_num:num->real)1)) [3];
    assume (real_le:real->real->bool) (a:real) (x:real) [4];
    assume (integer:real->bool) (a:real) [5];
    (x:real) =
    (real_add:real->real->real) ((floor:real->real) (x:real))
    ((frac:real->real) (x:real))
    ==> (real_lt:real->real->bool) ((frac:real->real) (x:real))
        ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((frac:real->real) (x:real))
    ==> (integer:real->bool) ((floor:real->real) (x:real))
    ==> (floor:real->real) (x:real) = (a:real) [6]
    proof
      assume (x:real) =
             (real_add:real->real->real) ((floor:real->real) (x:real))
             ((frac:real->real) (x:real)) [7];
      assume (real_lt:real->real->bool) ((frac:real->real) (x:real))
             ((real_of_num:num->real)1) [8];
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((frac:real->real) (x:real)) [9];
      assume (integer:real->bool) ((floor:real->real) (x:real)) [10];
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((floor:real->real) (x:real))
      (a:real)))
      ((real_of_num:num->real)1) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,10,9,8,7;
      ~((floor:real->real) (x:real) = (a:real))
      ==> ~(real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) ((floor:real->real) (x:real))
           (a:real)))
           ((real_of_num:num->real)1) [12]
      proof
        assume ~((floor:real->real) (x:real) = (a:real)) [13];
        (integer:real->bool)
        ((real_sub:real->real->real) ((floor:real->real) (x:real))
        (a:real)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INTEGER_CLOSED]),5,4,3,10,9,8,7,13;
        ~((real_sub:real->real->real) ((floor:real->real) (x:real))
          (a:real) =
          (real_of_num:num->real)0) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,10,9,8,7,13;
        (integer:real->bool)
        ((real_sub:real->real->real) ((floor:real->real) (x:real))
        (a:real)) /\
        ~((real_sub:real->real->real) ((floor:real->real) (x:real))
          (a:real) =
          (real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,10,9,8,7,13,14,15;
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((floor:real->real) (x:real))
        (a:real))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA),5,4,3,10,9,8,7,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_NOT_LT]),5,4,3,10,9,8,7,13,17;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((floor:real->real) (x:real))
      (a:real)))
      ((real_of_num:num->real)1)
      ==> (floor:real->real) (x:real) = (a:real) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),5,4,3,10,9,8,7,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(floor x - a) < &1") MP_TAC),5,4,3,10,9,8,7,11,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_ASSUME_TAC (SPEC (parse_term "x:real") FLOOR_FRAC)),5,4,3,6;
  (integer:real->bool) (a:real) /\
  (real_le:real->real->bool) (a:real) (x:real) /\
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))
  ==> (floor:real->real) (x:real) = (a:real) [19]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((frac:real->real) (x:real)) /\
  (real_lt:real->real->bool) ((frac:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (x:real) =
  (real_add:real->real->real) ((floor:real->real) (x:real))
  ((frac:real->real) (x:real))
  ==> (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) [20] by REAL_ARITH_TAC;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((frac:real->real) (x:real)) /\
  (real_lt:real->real->bool) ((frac:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (x:real) =
  (real_add:real->real->real) ((floor:real->real) (x:real))
  ((frac:real->real) (x:real))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),20;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1)) [22]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "x:real") FLOOR_FRAC)),21;
  (floor:real->real) (x:real) = (a:real)
  ==> (integer:real->bool) (a:real) /\
      (real_le:real->real->bool) (a:real) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1)) [23]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),22;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),19,23;
|miz}));;

let FLOOR_EQ_0 = Miz3_inline.prove
 (`!x. (floor x = &0) <=> &0 <= x /\ x < &1`,
  ("@binding:Library/floor.ml:333:4:FLOOR_EQ_0:0", {miz|!(x:real).
    ((floor:real->real) (x:real) = (real_of_num:num->real)0) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)) [1]
proof
  let x be real;
  ((integer:real->bool) ((real_of_num:num->real)0) /\
   (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   (real_lt:real->real->bool) (x:real)
   ((real_add:real->real->real) ((real_of_num:num->real)0)
   ((real_of_num:num->real)1))) =
  ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
   (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)) [2]
    by REWRITE_TAC [INTEGER_CLOSED; REAL_ADD_LID];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE]),2;
|miz}));;

let FLOOR = Miz3_inline.prove
 (`!x. integer(floor x) /\ floor(x) <= x /\ x < floor(x) + &1`,
  ("@binding:Library/floor.ml:338:4:FLOOR:0", {miz|!(x:real).
    (integer:real->bool) ((floor:real->real) (x:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1)) [1]
proof
  let x be real;
  (integer:real->bool) ((floor:real->real) (x:real))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((frac:real->real) (x:real)) /\
      (real_lt:real->real->bool) ((frac:real->real) (x:real))
      ((real_of_num:num->real)1) /\
      (x:real) =
      (real_add:real->real->real) ((floor:real->real) (x:real))
      ((frac:real->real) (x:real))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) [2]
  proof
    assume (integer:real->bool) ((floor:real->real) (x:real)) [3];
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((frac:real->real) (x:real)) /\
    (real_lt:real->real->bool) ((frac:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (x:real) =
    (real_add:real->real->real) ((floor:real->real) (x:real))
    ((frac:real->real) (x:real))
    ==> (real_le:real->real->bool) ((floor:real->real) (x:real))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1)) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((frac:real->real) (x:real)) /\
  (real_lt:real->real->bool) ((frac:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (x:real) =
  (real_add:real->real->real) ((floor:real->real) (x:real))
  ((frac:real->real) (x:real))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "x:real") FLOOR_FRAC)),5;
|miz}));;

let FLOOR_DOUBLE = Miz3_inline.prove
 (`!u. &2 * floor(u) <= floor(&2 * u) /\ floor(&2 * u) <= &2 * floor(u) + &1`,
  ("@binding:Library/floor.ml:344:4:FLOOR_DOUBLE:0", {miz|!(u:real).
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((floor:real->real) (u:real)))
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) /\
    (real_le:real->real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((floor:real->real) (u:real)))
    ((real_of_num:num->real)1)) [1]
proof
  !(u:real).
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((floor:real->real) (u:real)))
      ((floor:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) [2]
  proof
    let u be real;
    (integer:real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) /\
    (real_le:real->real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))
    ((real_add:real->real->real)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
    ((real_of_num:num->real)1))
    ==> (integer:real->bool) ((floor:real->real) (u:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (u:real)) (u:real) /\
    (real_lt:real->real->bool) (u:real)
    ((real_add:real->real->real) ((floor:real->real) (u:real))
    ((real_of_num:num->real)1))
    ==> ~(real_le:real->real->bool)
     ((real_add:real->real->real)
      ((floor:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
     ((real_of_num:num->real)1))
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((floor:real->real) (u:real))) [3] by REAL_ARITH_TAC;
    (integer:real->bool) ((floor:real->real) (u:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (u:real)) (u:real) /\
    (real_lt:real->real->bool) (u:real)
    ((real_add:real->real->real) ((floor:real->real) (u:real))
    ((real_of_num:num->real)1))
    ==> ~(real_le:real->real->bool)
         ((real_add:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (u:real)))
         ((real_of_num:num->real)1))
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((floor:real->real) (u:real))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&2 * u") FLOOR)),3;
    ~(real_le:real->real->bool)
     ((real_add:real->real->real)
      ((floor:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
     ((real_of_num:num->real)1))
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((floor:real->real) (u:real))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "u:real") FLOOR)),4;
    (integer:real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((floor:real->real) (u:real))) /\
    (integer:real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) /\
    ~(real_le:real->real->bool)
     ((real_add:real->real->real)
      ((floor:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
     ((real_of_num:num->real)1))
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((floor:real->real) (u:real))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INTEGER_CLOSED; FLOOR]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_REVERSE_INTEGERS),6;
  !(u:real).
      (real_le:real->real->bool)
      ((floor:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((floor:real->real) (u:real)))
      ((real_of_num:num->real)1)) [7]
  proof
    let u be real;
    (integer:real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) /\
    (real_le:real->real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))
    ((real_add:real->real->real)
     ((floor:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real)))
    ((real_of_num:num->real)1))
    ==> (integer:real->bool) ((floor:real->real) (u:real)) /\
        (real_le:real->real->bool) ((floor:real->real) (u:real))
        (u:real) /\
        (real_lt:real->real->bool) (u:real)
        ((real_add:real->real->real) ((floor:real->real) (u:real))
        ((real_of_num:num->real)1))
    ==> ~(real_le:real->real->bool)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((floor:real->real) (u:real)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
         ((floor:real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (u:real))) [8] by REAL_ARITH_TAC;
    (integer:real->bool) ((floor:real->real) (u:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (u:real)) (u:real) /\
    (real_lt:real->real->bool) (u:real)
    ((real_add:real->real->real) ((floor:real->real) (u:real))
    ((real_of_num:num->real)1))
    ==> ~(real_le:real->real->bool)
         ((real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((floor:real->real) (u:real)))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)1))
         ((floor:real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         (u:real))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "&2 * u") FLOOR)),8;
    ~(real_le:real->real->bool)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((floor:real->real) (u:real)))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
     ((floor:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "u:real") FLOOR)),9;
    (integer:real->bool)
    ((floor:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) /\
    (integer:real->bool)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((floor:real->real) (u:real)))
    ((real_of_num:num->real)1)) /\
    ~(real_le:real->real->bool)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((floor:real->real) (u:real)))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))
     ((floor:real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2) (u:real))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INTEGER_CLOSED; FLOOR]),10;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_REVERSE_INTEGERS),11;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz}));;

let FRAC_FLOOR = Miz3_inline.prove
 (`!x. frac(x) = x - floor(x)`,
  ("@binding:Library/floor.ml:351:4:FRAC_FLOOR:0", {miz|!(x:real).
    (frac:real->real) (x:real) =
    (real_sub:real->real->real) (x:real) ((floor:real->real) (x:real)) [1]
proof
  !(x:real).
      (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((frac:real->real) (x:real)) /\
      (real_lt:real->real->bool) ((frac:real->real) (x:real))
      ((real_of_num:num->real)1) /\
      (x:real) =
      (real_add:real->real->real) ((floor:real->real) (x:real))
      ((frac:real->real) (x:real))
      ==> (frac:real->real) (x:real) =
          (real_sub:real->real->real) (x:real)
          ((floor:real->real) (x:real)) [2] by REAL_ARITH_TAC;
  (!(x:real).
       (integer:real->bool) ((floor:real->real) (x:real)) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0)
       ((frac:real->real) (x:real)) /\
       (real_lt:real->real->bool) ((frac:real->real) (x:real))
       ((real_of_num:num->real)1) /\
       (x:real) =
       (real_add:real->real->real) ((floor:real->real) (x:real))
       ((frac:real->real) (x:real)))
  ==> (!(x:real).
           (frac:real->real) (x:real) =
           (real_sub:real->real->real) (x:real)
           ((floor:real->real) (x:real))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_FORALL),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC FLOOR_FRAC),3;
|miz}));;

let FLOOR_NUM = Miz3_inline.prove
 (`!n. floor(&n) = &n`,
  ("@binding:Library/floor.ml:355:4:FLOOR_NUM:0", {miz|!(n:num).
    (floor:real->real) ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)(n:num) [1]
proof
  !(n:num).
      (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(n:num)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1)) [2] by REAL_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE; INTEGER_CLOSED]),2;
|miz}));;

let REAL_LE_FLOOR = Miz3_inline.prove
 (`!x n. integer(n) ==> (n <= floor x <=> n <= x)`,
  ("@binding:Library/floor.ml:359:4:REAL_LE_FLOOR:0", {miz|!(x:real) (n:real).
    (integer:real->bool) (n:real)
    ==> (real_le:real->real->bool) (n:real)
        ((floor:real->real) (x:real)) =
        (real_le:real->real->bool) (n:real) (x:real) [1]
proof
  !(n:real) (x:real).
      (integer:real->bool) (n:real)
      ==> (real_le:real->real->bool) (n:real)
          ((floor:real->real) (x:real)) =
          (real_le:real->real->bool) (n:real) (x:real) [2]
  proof
    let n x be real;
    assume (integer:real->bool) (n:real) [3];
    (real_le:real->real->bool) (n:real) ((floor:real->real) (x:real))
    ==> (real_le:real->real->bool) (n:real) (x:real) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [FLOOR; REAL_LE_TRANS]),3;
    (integer:real->bool) ((floor:real->real) (x:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1))
    ==> ~(real_lt:real->real->bool) (x:real) (n:real)
    ==> ~(real_le:real->real->bool)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((real_of_num:num->real)1))
         (n:real) [5] by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    ~(real_lt:real->real->bool) (x:real) (n:real)
    ==> ~(real_le:real->real->bool)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((real_of_num:num->real)1))
         (n:real) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") FLOOR)),3,5;
    ~(real_lt:real->real->bool) (x:real) (n:real)
    ==> ~(real_lt:real->real->bool) ((floor:real->real) (x:real))
         (n:real) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_LT_INTEGERS; FLOOR]),3,6;
    (real_le:real->real->bool) (n:real) (x:real)
    ==> (real_le:real->real->bool) (n:real)
        ((floor:real->real) (x:real)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,4,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REAL_FLOOR_LE = Miz3_inline.prove
 (`!x n. integer n ==> (floor x <= n <=> x - &1 < n)`,
  ("@binding:Library/floor.ml:366:4:REAL_FLOOR_LE:0", {miz|!(x:real) (n:real).
    (integer:real->bool) (n:real)
    ==> (real_le:real->real->bool) ((floor:real->real) (x:real))
        (n:real) =
        (real_lt:real->real->bool)
        ((real_sub:real->real->real) (x:real)
        ((real_of_num:num->real)1))
        (n:real) [1]
proof
  let x n be real;
  assume (integer:real->bool) (n:real) [2];
  (real_le:real->real->bool)
  ((real_add:real->real->real) (n:real) ((real_of_num:num->real)1))
  (x:real) =
  (real_le:real->real->bool) (n:real)
  ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1)) [3]
    by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),2;
  ~(real_lt:real->real->bool) ((floor:real->real) (x:real))
   ((real_add:real->real->real) (n:real) ((real_of_num:num->real)1)) =
  ~(real_lt:real->real->bool)
   ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
   (n:real) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_NOT_LT; REAL_LE_FLOOR; INTEGER_CLOSED]),2,3;
  (real_lt:real->real->bool) ((floor:real->real) (x:real))
  ((real_add:real->real->real) (n:real) ((real_of_num:num->real)1)) =
  (real_lt:real->real->bool)
  ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
  (n:real) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(p <=> q) <=> (~p <=> ~q)")]),2,4;
  (real_le:real->real->bool)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1))
  ((real_add:real->real->real) (n:real) ((real_of_num:num->real)1)) =
  (real_lt:real->real->bool)
  ((real_sub:real->real->real) (x:real) ((real_of_num:num->real)1))
  (n:real) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM REAL_LT_INTEGERS; FLOOR; INTEGER_CLOSED]),2,5;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "x <= y <=> x + &1 <= y + &1")]),2,6;
|miz}));;

let REAL_FLOOR_LT = Miz3_inline.prove
 (`!x n. integer n ==> (floor x < n <=> x < n)`,
  ("@binding:Library/floor.ml:375:4:REAL_FLOOR_LT:0", {miz|!(x:real) (n:real).
    (integer:real->bool) (n:real)
    ==> (real_lt:real->real->bool) ((floor:real->real) (x:real))
        (n:real) =
        (real_lt:real->real->bool) (x:real) (n:real) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_LE_FLOOR];
|miz}));;

let REAL_LT_FLOOR = Miz3_inline.prove
 (`!x n. integer n ==> (n < floor x <=> n <= x - &1)`,
  ("@binding:Library/floor.ml:379:4:REAL_LT_FLOOR:0", {miz|!(x:real) (n:real).
    (integer:real->bool) (n:real)
    ==> (real_lt:real->real->bool) (n:real)
        ((floor:real->real) (x:real)) =
        (real_le:real->real->bool) (n:real)
        ((real_sub:real->real->real) (x:real)
        ((real_of_num:num->real)1)) [1] by SIMP_TAC [GSYM REAL_NOT_LE; REAL_FLOOR_LE];
|miz}));;

let FLOOR_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> ?n. floor(x) = &n`,
  ("@binding:Library/floor.ml:383:4:FLOOR_POS:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num).
             (floor:real->real) (x:real) =
             (real_of_num:num->real)(n:num)) [1]
proof
  let x be real;
  assume (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [2];
  (?(n:num).
       (real_abs:real->real) ((floor:real->real) (x:real)) =
       (real_of_num:num->real)(n:num))
  ==> (?(n:num).
           (floor:real->real) (x:real) = (real_of_num:num->real)(n:num)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [real_abs; REAL_LE_FLOOR; FLOOR; INTEGER_CLOSED]),2;
  (integer:real->bool) ((floor:real->real) (x:real))
  ==> (?(n:num).
           (floor:real->real) (x:real) = (real_of_num:num->real)(n:num)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [integer]),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (CONJUNCT1 (SPEC (parse_term "x:real") FLOOR))),2,4;
|miz}));;

let FLOOR_DIV_DIV = Miz3_inline.prove
 (`!m n. ~(m = 0) ==> floor(&n / &m) = &(n DIV m)`,
  ("@binding:Library/floor.ml:389:4:FLOOR_DIV_DIV:0", {miz|!(m:num) (n:num).
    ~((m:num) = 0)
    ==> (floor:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(m:num))) =
        (real_of_num:num->real)((n:num) DIV (m:num)) [1]
proof
  !(n:num) (m:num).
      ~((m:num) = 0)
      ==> (floor:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)(m:num))) =
          (real_of_num:num->real)((n:num) DIV (m:num)) [2]
  proof
    let n m be num;
    assume ~((m:num) = 0) [3];
    (n:num) = (n:num) DIV (m:num) * (m:num) + (n:num) MOD (m:num) /\
    (n:num) MOD (m:num) < (m:num)
    ==> (n:num) DIV (m:num) * (m:num) <= (n:num) /\
        (n:num) < ((n:num) DIV (m:num) + 1) * (m:num) [4] by ARITH_TAC;
    (n:num) DIV (m:num) * (m:num) <= (n:num) /\
    (n:num) < ((n:num) DIV (m:num) + 1) * (m:num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP DIVISION))),3,4;
    (real_le:real->real->bool)
    ((real_of_num:num->real)((n:num) DIV (m:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)(m:num))) /\
    (real_lt:real->real->bool)
    ((real_div:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)(m:num)))
    ((real_add:real->real->real)
     ((real_of_num:num->real)((n:num) DIV (m:num)))
    ((real_of_num:num->real)1)) [6] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_LE_RDIV_EQ;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  REAL_OF_NUM_LE;
  REAL_OF_NUM_MUL;
  REAL_OF_NUM_ADD;
  LT_NZ]),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE; INTEGER_CLOSED]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FLOOR_MONO = Miz3_inline.prove
 (`!x y. x <= y ==> floor x <= floor y`,
  ("@binding:Library/floor.ml:396:4:FLOOR_MONO:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real) (y:real)
    ==> (real_le:real->real->bool) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)) [1]
proof
  let x y be real;
  (integer:real->bool) ((floor:real->real) (y:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (y:real)) (y:real) /\
  (real_lt:real->real->bool) (y:real)
  ((real_add:real->real->real) ((floor:real->real) (y:real))
  ((real_of_num:num->real)1))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1))
  ==> ~(real_lt:real->real->bool) (y:real) (x:real)
  ==> ~(real_le:real->real->bool)
       ((real_add:real->real->real) ((floor:real->real) (y:real))
       ((real_of_num:num->real)1))
       ((floor:real->real) (x:real)) [2] by REAL_ARITH_TAC;
  ~(real_lt:real->real->bool) (y:real) (x:real)
  ==> ~(real_le:real->real->bool)
       ((real_add:real->real->real) ((floor:real->real) (y:real))
       ((real_of_num:num->real)1))
       ((floor:real->real) (x:real)) [3] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY ((o) MP_TAC (C SPEC FLOOR))
  [parse_term "x:real"; parse_term "y:real"]),2;
  ~(real_lt:real->real->bool) (y:real) (x:real)
  ==> ~(real_lt:real->real->bool) ((floor:real->real) (y:real))
       ((floor:real->real) (x:real)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FLOOR; REAL_LT_INTEGERS]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM REAL_NOT_LT]),4;
|miz}));;

let REAL_FLOOR_EQ = Miz3_inline.prove
 (`!x. floor x = x <=> integer x`,
  ("@binding:Library/floor.ml:402:4:REAL_FLOOR_EQ:0", {miz|!(x:real).
    ((floor:real->real) (x:real) = (x:real)) =
    (integer:real->bool) (x:real) [1] by REWRITE_TAC
  [GSYM FLOOR_UNIQUE; REAL_LE_REFL; REAL_ARITH (parse_term "x < x + &1")];
|miz}));;

let REAL_FLOOR_LT_REFL = Miz3_inline.prove
 (`!x. floor x < x <=> ~(integer x)`,
  ("@binding:Library/floor.ml:406:4:REAL_FLOOR_LT_REFL:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((floor:real->real) (x:real)) (x:real) =
    ~(integer:real->bool) (x:real) [1] by MESON_TAC [REAL_LT_LE; REAL_FLOOR_EQ; FLOOR];
|miz}));;

let REAL_FRAC_EQ_0 = Miz3_inline.prove
 (`!x. frac x = &0 <=> integer x`,
  ("@binding:Library/floor.ml:410:4:REAL_FRAC_EQ_0:0", {miz|!(x:real).
    ((frac:real->real) (x:real) = (real_of_num:num->real)0) =
    (integer:real->bool) (x:real) [1]
proof
  !(x:real).
      ((x:real) = (floor:real->real) (x:real)) =
      (integer:real->bool) (x:real) [2] by MESON_TAC [REAL_FLOOR_EQ];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAC_FLOOR; REAL_SUB_0]),2;
|miz}));;

let REAL_FRAC_POS_LT = Miz3_inline.prove
 (`!x. &0 < frac x <=> ~(integer x)`,
  ("@binding:Library/floor.ml:414:4:REAL_FRAC_POS_LT:0", {miz|!(x:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((frac:real->real) (x:real)) =
    ~(integer:real->bool) (x:real) [1] by REWRITE_TAC [FRAC_FLOOR; REAL_SUB_LT; REAL_FLOOR_LT_REFL];
|miz}));;

let FRAC_NUM = Miz3_inline.prove
 (`!n. frac(&n) = &0`,
  ("@binding:Library/floor.ml:418:4:FRAC_NUM:0", {miz|!(n:num).
    (frac:real->real) ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)0 [1] by REWRITE_TAC [REAL_FRAC_EQ_0; INTEGER_CLOSED];
|miz}));;

let REAL_FLOOR_REFL = Miz3_inline.prove
 (`!x. integer x ==> floor x = x`,
  ("@binding:Library/floor.ml:422:4:REAL_FLOOR_REFL:0", {miz|!(x:real).
    (integer:real->bool) (x:real)
    ==> (floor:real->real) (x:real) = (x:real) [1] by REWRITE_TAC [REAL_FLOOR_EQ];
|miz}));;

let REAL_FRAC_ZERO = Miz3_inline.prove
 (`!x. integer x ==> frac x = &0`,
  ("@binding:Library/floor.ml:426:4:REAL_FRAC_ZERO:0", {miz|!(x:real).
    (integer:real->bool) (x:real)
    ==> (frac:real->real) (x:real) = (real_of_num:num->real)0 [1] by REWRITE_TAC [REAL_FRAC_EQ_0];
|miz}));;

let REAL_FLOOR_ADD = Miz3_inline.prove
 (`!x y. floor(x + y) = if frac x + frac y < &1 then floor(x) + floor(y)
                        else (floor(x) + floor(y)) + &1`,
  ("@binding:Library/floor.ml:430:4:REAL_FLOOR_ADD:0", {miz|!(x:real) (y:real).
    (floor:real->real) ((real_add:real->real->real) (x:real) (y:real)) =
    (if (real_lt:real->real->bool)
        ((real_add:real->real->real) ((frac:real->real) (x:real))
        ((frac:real->real) (y:real)))
        ((real_of_num:num->real)1)
     then (real_add:real->real->real) ((floor:real->real) (x:real))
          ((floor:real->real) (y:real))
     else (real_add:real->real->real)
          ((real_add:real->real->real) ((floor:real->real) (x:real))
          ((floor:real->real) (y:real)))
          ((real_of_num:num->real)1)) [1]
proof
  let x y be real;
  (integer:real->bool)
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1)) [2]
    by ASM_MESON_TAC [INTEGER_CLOSED; FLOOR];
  (integer:real->bool)
  ((floor:real->real) ((real_add:real->real->real) (x:real) (y:real))) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((frac:real->real) ((real_add:real->real->real) (x:real) (y:real))) /\
  (real_lt:real->real->bool)
  ((frac:real->real) ((real_add:real->real->real) (x:real) (y:real)))
  ((real_of_num:num->real)1) /\
  (real_add:real->real->real) (x:real) (y:real) =
  (real_add:real->real->real)
  ((floor:real->real) ((real_add:real->real->real) (x:real) (y:real)))
  ((frac:real->real) ((real_add:real->real->real) (x:real) (y:real)))
  ==> (integer:real->bool) ((floor:real->real) (y:real)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((frac:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((frac:real->real) (y:real))
      ((real_of_num:num->real)1) /\
      (y:real) =
      (real_add:real->real->real) ((floor:real->real) (y:real))
      ((frac:real->real) (y:real))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((frac:real->real) (x:real)) /\
      (real_lt:real->real->bool) ((frac:real->real) (x:real))
      ((real_of_num:num->real)1) /\
      (x:real) =
      (real_add:real->real->real) ((floor:real->real) (x:real))
      ((frac:real->real) (x:real))
  ==> (real_le:real->real->bool)
      (if (real_lt:real->real->bool)
          ((real_add:real->real->real) ((frac:real->real) (x:real))
          ((frac:real->real) (y:real)))
          ((real_of_num:num->real)1)
       then (real_add:real->real->real) ((floor:real->real) (x:real))
            ((floor:real->real) (y:real))
       else (real_add:real->real->real)
            ((real_add:real->real->real) ((floor:real->real) (x:real))
            ((floor:real->real) (y:real)))
            ((real_of_num:num->real)1))
      ((real_add:real->real->real) (x:real) (y:real)) /\
      (real_lt:real->real->bool)
      ((real_add:real->real->real) (x:real) (y:real))
      ((real_add:real->real->real)
       (if (real_lt:real->real->bool)
           ((real_add:real->real->real) ((frac:real->real) (x:real))
           ((frac:real->real) (y:real)))
           ((real_of_num:num->real)1)
        then (real_add:real->real->real) ((floor:real->real) (x:real))
             ((floor:real->real) (y:real))
        else (real_add:real->real->real)
             ((real_add:real->real->real) ((floor:real->real) (x:real))
             ((floor:real->real) (y:real)))
             ((real_of_num:num->real)1))
      ((real_of_num:num->real)1)) [3] by REAL_ARITH_TAC;
  (real_le:real->real->bool)
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1))
  ((real_add:real->real->real) (x:real) (y:real)) /\
  (real_lt:real->real->bool)
  ((real_add:real->real->real) (x:real) (y:real))
  ((real_add:real->real->real)
   (if (real_lt:real->real->bool)
       ((real_add:real->real->real) ((frac:real->real) (x:real))
       ((frac:real->real) (y:real)))
       ((real_of_num:num->real)1)
    then (real_add:real->real->real) ((floor:real->real) (x:real))
         ((floor:real->real) (y:real))
    else (real_add:real->real->real)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((floor:real->real) (y:real)))
         ((real_of_num:num->real)1))
  ((real_of_num:num->real)1)) [4] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY ((o) MP_TAC (C SPEC FLOOR_FRAC))
  [parse_term "x:real"; parse_term "y:real"; parse_term "x + y:real"]),3;
  (integer:real->bool)
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1)) /\
  (real_le:real->real->bool)
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1))
  ((real_add:real->real->real) (x:real) (y:real)) /\
  (real_lt:real->real->bool)
  ((real_add:real->real->real) (x:real) (y:real))
  ((real_add:real->real->real)
   (if (real_lt:real->real->bool)
       ((real_add:real->real->real) ((frac:real->real) (x:real))
       ((frac:real->real) (y:real)))
       ((real_of_num:num->real)1)
    then (real_add:real->real->real) ((floor:real->real) (x:real))
         ((floor:real->real) (y:real))
    else (real_add:real->real->real)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((floor:real->real) (y:real)))
         ((real_of_num:num->real)1))
  ((real_of_num:num->real)1)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE]),5;
|miz}));;

let REAL_FLOOR_TRIANGLE = Miz3_inline.prove
 (`!x y. floor(x) + floor(y) <= floor(x + y) /\
         floor(x + y) <= (floor x + floor y) + &1`,
  ("@binding:Library/floor.ml:438:4:REAL_FLOOR_TRIANGLE:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((floor:real->real) (y:real)))
    ((floor:real->real)
    ((real_add:real->real->real) (x:real) (y:real))) /\
    (real_le:real->real->bool)
    ((floor:real->real)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_add:real->real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((floor:real->real) (y:real)))
    ((real_of_num:num->real)1)) [1]
proof
  let x y be real;
  (real_lt:real->real->bool)
  ((real_add:real->real->real) ((frac:real->real) (x:real))
  ((frac:real->real) (y:real)))
  ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((floor:real->real) (y:real)))
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((floor:real->real) (y:real))) /\
      (real_le:real->real->bool)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((floor:real->real) (y:real)))
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((floor:real->real) (x:real))
       ((floor:real->real) (y:real)))
      ((real_of_num:num->real)1)) [2]
  proof
    assume (real_lt:real->real->bool)
           ((real_add:real->real->real) ((frac:real->real) (x:real))
           ((frac:real->real) (y:real)))
           ((real_of_num:num->real)1) [3];
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((floor:real->real) (y:real)))
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((floor:real->real) (y:real))) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((floor:real->real) (y:real)))
    ((real_add:real->real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((floor:real->real) (y:real)))
    ((real_of_num:num->real)1)) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~(real_lt:real->real->bool)
   ((real_add:real->real->real) ((frac:real->real) (x:real))
   ((frac:real->real) (y:real)))
   ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((floor:real->real) (y:real)))
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((floor:real->real) (x:real))
       ((floor:real->real) (y:real)))
      ((real_of_num:num->real)1)) /\
      (real_le:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((floor:real->real) (x:real))
       ((floor:real->real) (y:real)))
      ((real_of_num:num->real)1))
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((floor:real->real) (x:real))
       ((floor:real->real) (y:real)))
      ((real_of_num:num->real)1)) [5]
  proof
    assume ~(real_lt:real->real->bool)
            ((real_add:real->real->real) ((frac:real->real) (x:real))
            ((frac:real->real) (y:real)))
            ((real_of_num:num->real)1) [6];
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((floor:real->real) (y:real)))
    ((real_add:real->real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((floor:real->real) (y:real)))
    ((real_of_num:num->real)1)) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((floor:real->real) (y:real)))
    ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((floor:real->real) (y:real)))
    ((real_of_num:num->real)1)) [7]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,7;
  (real_le:real->real->bool)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((floor:real->real) (y:real)))
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1)) /\
  (real_le:real->real->bool)
  (if (real_lt:real->real->bool)
      ((real_add:real->real->real) ((frac:real->real) (x:real))
      ((frac:real->real) (y:real)))
      ((real_of_num:num->real)1)
   then (real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real))
   else (real_add:real->real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((floor:real->real) (y:real)))
        ((real_of_num:num->real)1))
  ((real_add:real->real->real)
   ((real_add:real->real->real) ((floor:real->real) (x:real))
   ((floor:real->real) (y:real)))
  ((real_of_num:num->real)1)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_FLOOR_ADD]),8;
|miz}));;

let REAL_FLOOR_NEG = Miz3_inline.prove
 (`!x. floor(--x) = if integer x then --x else --(floor x + &1)`,
  ("@binding:Library/floor.ml:444:4:REAL_FLOOR_NEG:0", {miz|!(x:real).
    (floor:real->real) ((real_neg:real->real) (x:real)) =
    (if (integer:real->bool) (x:real)
     then (real_neg:real->real) (x:real)
     else (real_neg:real->real)
          ((real_add:real->real->real) ((floor:real->real) (x:real))
          ((real_of_num:num->real)1))) [1]
proof
  let x be real;
  (integer:real->bool) (x:real)
  ==> (floor:real->real) ((real_neg:real->real) (x:real)) =
      (real_neg:real->real) (x:real) [2]
  proof
    assume (integer:real->bool) (x:real) [3];
    (floor:real->real) (x:real) = (x:real)
    ==> (real_le:real->real->bool) (x:real) (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) (x:real)
        ((real_of_num:num->real)1))
    ==> (real_le:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real) ((real_neg:real->real) (x:real))
        ((real_of_num:num->real)1)) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    ((floor:real->real) (x:real) = (x:real)) =
    (integer:real->bool) (x:real)
    ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
        (real_le:real->real->bool) ((floor:real->real) (x:real))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))
    ==> (integer:real->bool) ((real_neg:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real) ((real_neg:real->real) (x:real))
        ((real_of_num:num->real)1)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),3,4;
    (integer:real->bool) ((floor:real->real) (x:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1))
    ==> (integer:real->bool) ((real_neg:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real) ((real_neg:real->real) (x:real))
        ((real_of_num:num->real)1)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") REAL_FLOOR_EQ)),3,5;
    (integer:real->bool) ((real_neg:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (x:real)) /\
    (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_of_num:num->real)1)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") FLOOR)),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE]),3,7;
  ~(integer:real->bool) (x:real)
  ==> (floor:real->real) ((real_neg:real->real) (x:real)) =
      (real_neg:real->real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) [8]
  proof
    assume ~(integer:real->bool) (x:real) [9];
    ~((floor:real->real) (x:real) = (x:real))
    ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
        (real_le:real->real->bool) ((floor:real->real) (x:real))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))
    ==> (real_le:real->real->bool)
        ((real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1)))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real)
         ((real_neg:real->real)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((real_of_num:num->real)1)))
        ((real_of_num:num->real)1)) [10]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),9;
    ((floor:real->real) (x:real) = (x:real)) =
    (integer:real->bool) (x:real)
    ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
        (real_le:real->real->bool) ((floor:real->real) (x:real))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))
    ==> (integer:real->bool)
        ((real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))) /\
        (real_le:real->real->bool)
        ((real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1)))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real)
         ((real_neg:real->real)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((real_of_num:num->real)1)))
        ((real_of_num:num->real)1)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),9,10;
    (integer:real->bool) ((floor:real->real) (x:real)) /\
    (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1))
    ==> (integer:real->bool)
        ((real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))) /\
        (real_le:real->real->bool)
        ((real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1)))
        ((real_neg:real->real) (x:real)) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
        ((real_add:real->real->real)
         ((real_neg:real->real)
         ((real_add:real->real->real) ((floor:real->real) (x:real))
         ((real_of_num:num->real)1)))
        ((real_of_num:num->real)1)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") REAL_FLOOR_EQ)),9,11;
    (integer:real->bool)
    ((real_neg:real->real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1))) /\
    (real_le:real->real->bool)
    ((real_neg:real->real)
    ((real_add:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)1)))
    ((real_neg:real->real) (x:real)) /\
    (real_lt:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real)
     ((real_neg:real->real)
     ((real_add:real->real->real) ((floor:real->real) (x:real))
     ((real_of_num:num->real)1)))
    ((real_of_num:num->real)1)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "x:real") FLOOR)),9,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE]),9,13;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,8;
|miz}));;

let REAL_FRAC_ADD = Miz3_inline.prove
 (`!x y. frac(x + y) = if frac x + frac y < &1 then frac(x) + frac(y)
                       else (frac(x) + frac(y)) - &1`,
  ("@binding:Library/floor.ml:451:4:REAL_FRAC_ADD:0", {miz|!(x:real) (y:real).
    (frac:real->real) ((real_add:real->real->real) (x:real) (y:real)) =
    (if (real_lt:real->real->bool)
        ((real_add:real->real->real) ((frac:real->real) (x:real))
        ((frac:real->real) (y:real)))
        ((real_of_num:num->real)1)
     then (real_add:real->real->real) ((frac:real->real) (x:real))
          ((frac:real->real) (y:real))
     else (real_sub:real->real->real)
          ((real_add:real->real->real) ((frac:real->real) (x:real))
          ((frac:real->real) (y:real)))
          ((real_of_num:num->real)1)) [1]
proof
  !(x:real) (y:real).
      (real_sub:real->real->real)
      ((real_add:real->real->real) (x:real) (y:real))
      (if (real_lt:real->real->bool)
          ((real_add:real->real->real)
           ((real_sub:real->real->real) (x:real)
           ((floor:real->real) (x:real)))
          ((real_sub:real->real->real) (y:real)
          ((floor:real->real) (y:real))))
          ((real_of_num:num->real)1)
       then (real_add:real->real->real) ((floor:real->real) (x:real))
            ((floor:real->real) (y:real))
       else (real_add:real->real->real)
            ((real_add:real->real->real) ((floor:real->real) (x:real))
            ((floor:real->real) (y:real)))
            ((real_of_num:num->real)1)) =
      (if (real_lt:real->real->bool)
          ((real_add:real->real->real)
           ((real_sub:real->real->real) (x:real)
           ((floor:real->real) (x:real)))
          ((real_sub:real->real->real) (y:real)
          ((floor:real->real) (y:real))))
          ((real_of_num:num->real)1)
       then (real_add:real->real->real)
            ((real_sub:real->real->real) (x:real)
            ((floor:real->real) (x:real)))
            ((real_sub:real->real->real) (y:real)
            ((floor:real->real) (y:real)))
       else (real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_sub:real->real->real) (x:real)
             ((floor:real->real) (x:real)))
            ((real_sub:real->real->real) (y:real)
            ((floor:real->real) (y:real))))
            ((real_of_num:num->real)1)) [2] by REAL_ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAC_FLOOR; REAL_FLOOR_ADD]),2;
|miz}));;

let FLOOR_POS_LE = Miz3_inline.prove
 (`!x. &0 <= floor x <=> &0 <= x`,
  ("@binding:Library/floor.ml:456:4:FLOOR_POS_LE:0", {miz|!(x:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((floor:real->real) (x:real)) =
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) [1] by SIMP_TAC [REAL_LE_FLOOR; INTEGER_CLOSED];
|miz}));;

let FRAC_UNIQUE = Miz3_inline.prove
 (`!x a. integer(x - a) /\ &0 <= a /\ a < &1 <=> frac x = a`,
  ("@binding:Library/floor.ml:460:4:FRAC_UNIQUE:0", {miz|!(x:real) (a:real).
    ((integer:real->bool)
     ((real_sub:real->real->real) (x:real) (a:real)) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)1)) =
    (frac:real->real) (x:real) =
    (a:real) [1]
proof
  !(x:real) (a:real).
      ((integer:real->bool)
       ((real_sub:real->real->real) (x:real) (a:real)) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
       (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)1)) =
      (floor:real->real) (x:real) =
      (real_sub:real->real->real) (x:real) (a:real) [2]
  proof
    let x a be real;
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)1)) =
    ((real_le:real->real->bool)
    ((real_sub:real->real->real) (x:real) (a:real))
    (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real)
    ((real_sub:real->real->real) (x:real) (a:real))
    ((real_of_num:num->real)1))) [3] by REAL_ARITH_TAC;
    ((integer:real->bool)
     ((real_sub:real->real->real) (x:real) (a:real)) /\
     (real_le:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)1)) =
    ((integer:real->bool)
     ((real_sub:real->real->real) (x:real) (a:real)) /\
     (real_le:real->real->bool)
     ((real_sub:real->real->real) (x:real) (a:real))
     (x:real) /\
     (real_lt:real->real->bool) (x:real)
     ((real_add:real->real->real)
      ((real_sub:real->real->real) (x:real) (a:real))
     ((real_of_num:num->real)1))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE]),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FRAC_FLOOR; REAL_ARITH (parse_term "x - f:real = a <=> f = x - a")]),2;
|miz}));;

let REAL_FRAC_EQ = Miz3_inline.prove
 (`!x. frac x = x <=> &0 <= x /\ x < &1`,
  ("@binding:Library/floor.ml:466:4:REAL_FRAC_EQ:0", {miz|!(x:real).
    ((frac:real->real) (x:real) = (x:real)) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)) [1] by REWRITE_TAC [GSYM FRAC_UNIQUE; REAL_SUB_REFL; INTEGER_CLOSED];
|miz}));;

let INTEGER_ROUND = Miz3_inline.prove
 (`!x. ?n. integer n /\ abs(x - n) <= &1 / &2`,
  ("@binding:Library/floor.ml:470:4:INTEGER_ROUND:0", {miz|!(x:real).
    ?(n:real).
        (integer:real->bool) (n:real) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (n:real)))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [1]
proof
  let x be real;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((floor:real->real) (x:real))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [2] by REAL_ARITH_TAC;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (x:real)) (x:real) /\
  (real_lt:real->real->bool) (x:real)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1))
  ==> (integer:real->bool) ((floor:real->real) (x:real)) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((floor:real->real) (x:real))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (integer:real->bool)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1)) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INTEGER_CLOSED]),2;
  (integer:real->bool) ((floor:real->real) (x:real)) /\
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (x:real) ((floor:real->real) (x:real))))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2)) \/
  (integer:real->bool)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1)) /\
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (x:real)
  ((real_add:real->real->real) ((floor:real->real) (x:real))
  ((real_of_num:num->real)1))))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "x:real") FLOOR)),3;
  ?(a:real).
      (integer:real->bool) (a:real) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (a:real)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) \/
      (integer:real->bool)
      ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1)) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real)
      ((real_add:real->real->real) (a:real) ((real_of_num:num->real)1))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "floor x")),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (MESON [] (parse_term "!a. P a \\/ P(a + &1) ==> ?x. P x"))),5;
|miz}));;

let FRAC_DIV_MOD = Miz3_inline.prove
 (`!m n. ~(n = 0) ==> frac(&m / &n) = &(m MOD n) / &n`,
  ("@binding:Library/floor.ml:476:4:FRAC_DIV_MOD:0", {miz|!(m:num) (n:num).
    ~((n:num) = 0)
    ==> (frac:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)(n:num))) =
        (real_div:real->real->real)
        ((real_of_num:num->real)((m:num) MOD (n:num)))
        ((real_of_num:num->real)(n:num)) [1]
proof
  let m n be num;
  assume ~((n:num) = 0) [2];
  (integer:real->bool)
  ((real_div:real->real->real)
   ((real_of_num:num->real)((m:num) DIV (n:num) * (n:num)))
  ((real_of_num:num->real)(n:num))) [3] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_MUL;
  REAL_OF_NUM_EQ;
  INTEGER_CLOSED;
  REAL_FIELD (parse_term "~(n:real = &0) ==> (x * n) / n = x")]),2;
  (integer:real->bool)
  ((real_div:real->real->real)
   ((real_sub:real->real->real)
    ((real_of_num:num->real)((m:num) DIV (n:num) * (n:num) +
                             (m:num) MOD (n:num)))
   ((real_of_num:num->real)((m:num) MOD (n:num))))
  ((real_of_num:num->real)(n:num))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_OF_NUM_SUB; ONCE_REWRITE_RULE [ADD_SYM] LE_ADD; ADD_SUB]),2,3;
  (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
  (m:num) MOD (n:num) < (n:num)
  ==> (integer:real->bool)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(m:num))
       ((real_of_num:num->real)((m:num) MOD (n:num))))
      ((real_of_num:num->real)(n:num))) [5] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     GEN_REWRITE_TAC
       ((o) ((o) ((o) RAND_CONV LAND_CONV) LAND_CONV) RAND_CONV)
       [CONJUNCT1 th])),2,4;
  (~((n:num) = 0)
   ==> (m:num) = (m:num) DIV (n:num) * (n:num) + (m:num) MOD (n:num) /\
       (m:num) MOD (n:num) < (n:num))
  ==> (integer:real->bool)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(m:num))
       ((real_of_num:num->real)((m:num) MOD (n:num))))
      ((real_of_num:num->real)(n:num))) /\
      (real_lt:real->real->bool)
      ((real_of_num:num->real)((m:num) MOD (n:num)))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(n:num))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_LT; REAL_MUL_LID]),2,5;
  (integer:real->bool)
  ((real_div:real->real->real)
   ((real_sub:real->real->real) ((real_of_num:num->real)(m:num))
   ((real_of_num:num->real)((m:num) MOD (n:num))))
  ((real_of_num:num->real)(n:num))) /\
  (real_lt:real->real->bool)
  ((real_of_num:num->real)((m:num) MOD (n:num)))
  ((real_mul:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)(n:num))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "m:num"; parse_term "n:num"] DIVISION)),2,6;
  (integer:real->bool)
  ((real_sub:real->real->real)
   ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
   ((real_of_num:num->real)(n:num)))
  ((real_div:real->real->real)
   ((real_of_num:num->real)((m:num) MOD (n:num)))
  ((real_of_num:num->real)(n:num)))) /\
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real)
   ((real_of_num:num->real)((m:num) MOD (n:num)))
  ((real_of_num:num->real)(n:num))) /\
  (real_lt:real->real->bool)
  ((real_div:real->real->real)
   ((real_of_num:num->real)((m:num) MOD (n:num)))
  ((real_of_num:num->real)(n:num)))
  ((real_of_num:num->real)1) [8] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_LE_DIV;
  REAL_POS;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  LE_1;
  REAL_ARITH (parse_term "x / a - y / a:real = (x - y) / a")]),2,7;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM FRAC_UNIQUE]),2,8;
|miz}));;

let FRAC_NEG = Miz3_inline.prove
 (`!x. frac(--x) = if integer x then &0 else &1 - frac x`,
  ("@binding:Library/floor.ml:490:4:FRAC_NEG:0", {miz|!(x:real).
    (frac:real->real) ((real_neg:real->real) (x:real)) =
    (if (integer:real->bool) (x:real)
     then (real_of_num:num->real)0
     else (real_sub:real->real->real) ((real_of_num:num->real)1)
          ((frac:real->real) (x:real))) [1]
proof
  let x be real;
  (integer:real->bool) (x:real)
  ==> (real_sub:real->real->real) ((real_neg:real->real) (x:real))
      ((real_neg:real->real) (x:real)) =
      (if (T:bool)
       then (real_of_num:num->real)0
       else (real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_sub:real->real->real) (x:real)
            ((floor:real->real) (x:real)))) [2]
  proof
    assume (integer:real->bool) (x:real) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
  ~(integer:real->bool) (x:real)
  ==> (real_sub:real->real->real) ((real_neg:real->real) (x:real))
      ((real_neg:real->real)
      ((real_add:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)1))) =
      (if (F:bool)
       then (real_of_num:num->real)0
       else (real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_sub:real->real->real) (x:real)
            ((floor:real->real) (x:real)))) [4]
  proof
    assume ~(integer:real->bool) (x:real) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
  (real_sub:real->real->real) ((real_neg:real->real) (x:real))
  (if (integer:real->bool) (x:real)
   then (real_neg:real->real) (x:real)
   else (real_neg:real->real)
        ((real_add:real->real->real) ((floor:real->real) (x:real))
        ((real_of_num:num->real)1))) =
  (if (integer:real->bool) (x:real)
   then (real_of_num:num->real)0
   else (real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_sub:real->real->real) (x:real)
        ((floor:real->real) (x:real)))) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FRAC_FLOOR; REAL_FLOOR_NEG]),6;
|miz}));;

let REAL_FLOOR_FLOOR_DIV = Miz3_inline.prove
 (`!x n. floor(floor x / &n) = floor(x / &n)`,
  ("@binding:Library/floor.ml:495:4:REAL_FLOOR_FLOOR_DIV:0", {miz|!(x:real) (n:num).
    (floor:real->real)
    ((real_div:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)(n:num))) =
    (floor:real->real)
    ((real_div:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))) [1]
proof
  let x be real;
  let n be num;
  (n:num) = 0
  ==> (floor:real->real)
      ((real_div:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)(n:num))) =
      (floor:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))) [2]
  proof
    assume (n:num) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_div; REAL_INV_0; REAL_MUL_RZERO]),3;
  ~((n:num) = 0)
  ==> (floor:real->real)
      ((real_div:real->real->real) ((floor:real->real) (x:real))
      ((real_of_num:num->real)(n:num))) =
      (floor:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))) [4]
  proof
    assume ~((n:num) = 0) [5];
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((floor:real->real)
     ((real_div:real->real->real) (x:real)
     ((real_of_num:num->real)(n:num))))
    ((real_of_num:num->real)(n:num)))
    (x:real) /\
    (real_lt:real->real->bool) (x:real)
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((floor:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))))
     ((real_of_num:num->real)1))
    ((real_of_num:num->real)(n:num))) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [GSYM REAL_LT_LDIV_EQ; GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; FLOOR]),5;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((floor:real->real)
     ((real_div:real->real->real) (x:real)
     ((real_of_num:num->real)(n:num))))
    ((real_of_num:num->real)(n:num)))
    ((floor:real->real) (x:real)) /\
    (real_lt:real->real->bool) ((floor:real->real) (x:real))
    ((real_mul:real->real->real)
     ((real_add:real->real->real)
      ((floor:real->real)
      ((real_div:real->real->real) (x:real)
      ((real_of_num:num->real)(n:num))))
     ((real_of_num:num->real)1))
    ((real_of_num:num->real)(n:num))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_FLOOR_LT; REAL_LE_FLOOR; FLOOR; INTEGER_CLOSED]),5,6;
    (real_le:real->real->bool)
    ((floor:real->real)
    ((real_div:real->real->real) (x:real)
    ((real_of_num:num->real)(n:num))))
    ((real_div:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)(n:num))) /\
    (real_lt:real->real->bool)
    ((real_div:real->real->real) ((floor:real->real) (x:real))
    ((real_of_num:num->real)(n:num)))
    ((real_add:real->real->real)
     ((floor:real->real)
     ((real_div:real->real->real) (x:real)
     ((real_of_num:num->real)(n:num))))
    ((real_of_num:num->real)1)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_LT_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),5,7;
    (floor:real->real)
    ((real_mul:real->real->real) ((floor:real->real) (x:real))
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))) =
    (floor:real->real)
    ((real_mul:real->real->real) (x:real)
    ((real_inv:real->real) ((real_of_num:num->real)(n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div; GSYM FLOOR_UNIQUE; FLOOR]),5,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_div; REAL_INV_0; REAL_MUL_RZERO]),5,9;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Assertions that there are integers between well-spaced reals.             *)
(* ------------------------------------------------------------------------- *)

let INTEGER_EXISTS_BETWEEN_ALT = Miz3_inline.prove
 (`!x y. x + &1 <= y ==> ?n. integer n /\ x < n /\ n <= y`,
  ("@binding:Library/floor.ml:509:4:INTEGER_EXISTS_BETWEEN_ALT:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    (y:real)
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             (real_lt:real->real->bool) (x:real) (n:real) /\
             (real_le:real->real->bool) (n:real) (y:real)) [1]
proof
  let x y be real;
  assume (real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real) [2];
  (integer:real->bool) ((floor:real->real) (y:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (y:real)) (y:real) /\
  (real_lt:real->real->bool) (y:real)
  ((real_add:real->real->real) ((floor:real->real) (y:real))
  ((real_of_num:num->real)1))
  ==> (real_lt:real->real->bool) (x:real) ((floor:real->real) (y:real)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REAL_ARITH_TAC),2;
  (integer:real->bool) ((floor:real->real) (y:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (y:real)) (y:real) /\
  (real_lt:real->real->bool) (y:real)
  ((real_add:real->real->real) ((floor:real->real) (y:real))
  ((real_of_num:num->real)1))
  ==> (integer:real->bool) ((floor:real->real) (y:real)) /\
      (real_lt:real->real->bool) (x:real) ((floor:real->real) (y:real)) /\
      (real_le:real->real->bool) ((floor:real->real) (y:real)) (y:real) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),2,3;
  (integer:real->bool) ((floor:real->real) (y:real)) /\
  (real_lt:real->real->bool) (x:real) ((floor:real->real) (y:real)) /\
  (real_le:real->real->bool) ((floor:real->real) (y:real)) (y:real) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "y:real") FLOOR)),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "floor y")),2,5;
|miz}));;

let INTEGER_EXISTS_BETWEEN_LT = Miz3_inline.prove
 (`!x y. x + &1 < y ==> ?n. integer n /\ x < n /\ n < y`,
  ("@binding:Library/floor.ml:514:4:INTEGER_EXISTS_BETWEEN_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    (y:real)
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             (real_lt:real->real->bool) (x:real) (n:real) /\
             (real_lt:real->real->bool) (n:real) (y:real)) [1]
proof
  let x y be real;
  assume (real_lt:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real) [2];
  (integer:real->bool) (y:real)
  ==> (?(n:real).
           (integer:real->bool) (n:real) /\
           (real_lt:real->real->bool) (x:real) (n:real) /\
           (real_lt:real->real->bool) (n:real) (y:real)) [3]
  proof
    assume (integer:real->bool) (y:real) [4];
    (real_lt:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1))
    (y:real) [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),2,4;
    (integer:real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1))
    (y:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "y - &1:real")),2,4,6;
  ~(integer:real->bool) (y:real)
  ==> (?(n:real).
           (integer:real->bool) (n:real) /\
           (real_lt:real->real->bool) (x:real) (n:real) /\
           (real_lt:real->real->bool) (n:real) (y:real)) [7]
  proof
    assume ~(integer:real->bool) (y:real) [8];
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (integer:real->bool) (n:real) [9]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [10];
      assume (real_lt:real->real->bool) (x:real) (n:real) [11];
      assume (integer:real->bool) (n:real) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,12,11,10;
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real) [13]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [14];
      assume (real_lt:real->real->bool) (x:real) (n:real) [15];
      assume (integer:real->bool) (n:real) [16];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,16,15,14;
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (real_lt:real->real->bool) (n:real) (y:real) [17]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [18];
      assume (real_lt:real->real->bool) (x:real) (n:real) [19];
      assume (integer:real->bool) (n:real) [20];
      ~((n:real) = (y:real)) [21]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,20,19,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,20,19,18,21;
    !(n:real).
        (integer:real->bool) (n:real) /\
        (real_lt:real->real->bool) (x:real) (n:real) /\
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (integer:real->bool) (n:real) /\
            (real_lt:real->real->bool) (x:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (y:real) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT STRIP_TAC),2,8,9,13,17;
    (?(n:real).
         (integer:real->bool) (n:real) /\
         (real_lt:real->real->bool) (x:real) (n:real) /\
         (real_le:real->real->bool) (n:real) (y:real))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             (real_lt:real->real->bool) (x:real) (n:real) /\
             (real_lt:real->real->bool) (n:real) (y:real)) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,8,22;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP INTEGER_EXISTS_BETWEEN_ALT))
     (MATCH_MP REAL_LT_IMP_LE))),2,8,23;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "integer y")),2,3,7;
|miz}));;

let INTEGER_EXISTS_BETWEEN = Miz3_inline.prove
 (`!x y. x + &1 <= y ==> ?n. integer n /\ x <= n /\ n < y`,
  ("@binding:Library/floor.ml:524:4:INTEGER_EXISTS_BETWEEN:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) ((real_of_num:num->real)1))
    (y:real)
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             (real_le:real->real->bool) (x:real) (n:real) /\
             (real_lt:real->real->bool) (n:real) (y:real)) [1]
proof
  let x y be real;
  assume (real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real) [2];
  (integer:real->bool) (y:real)
  ==> (?(n:real).
           (integer:real->bool) (n:real) /\
           (real_le:real->real->bool) (x:real) (n:real) /\
           (real_lt:real->real->bool) (n:real) (y:real)) [3]
  proof
    assume (integer:real->bool) (y:real) [4];
    (real_le:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1))
    (y:real) [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),2,4;
    (integer:real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_le:real->real->bool) (x:real)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1)) /\
    (real_lt:real->real->bool)
    ((real_sub:real->real->real) (y:real) ((real_of_num:num->real)1))
    (y:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "y - &1:real")),2,4,6;
  ~(integer:real->bool) (y:real)
  ==> (?(n:real).
           (integer:real->bool) (n:real) /\
           (real_le:real->real->bool) (x:real) (n:real) /\
           (real_lt:real->real->bool) (n:real) (y:real)) [7]
  proof
    assume ~(integer:real->bool) (y:real) [8];
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (integer:real->bool) (n:real) [9]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [10];
      assume (real_lt:real->real->bool) (x:real) (n:real) [11];
      assume (integer:real->bool) (n:real) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,12,11,10;
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (real_le:real->real->bool) (x:real) (n:real) [13]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [14];
      assume (real_lt:real->real->bool) (x:real) (n:real) [15];
      assume (integer:real->bool) (n:real) [16];
      (real_le:real->real->bool) (x:real) (n:real) [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,8,16,15,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,16,15,14,17;
    !(n:real).
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (real_lt:real->real->bool) (x:real) (n:real)
        ==> (integer:real->bool) (n:real)
        ==> (real_lt:real->real->bool) (n:real) (y:real) [18]
    proof
      let n be real;
      assume (real_le:real->real->bool) (n:real) (y:real) [19];
      assume (real_lt:real->real->bool) (x:real) (n:real) [20];
      assume (integer:real->bool) (n:real) [21];
      ~((n:real) = (y:real)) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,21,20,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_LE]),2,8,21,20,19,22;
    !(n:real).
        (integer:real->bool) (n:real) /\
        (real_lt:real->real->bool) (x:real) (n:real) /\
        (real_le:real->real->bool) (n:real) (y:real)
        ==> (integer:real->bool) (n:real) /\
            (real_le:real->real->bool) (x:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (y:real) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT STRIP_TAC),2,8,9,13,18;
    (?(n:real).
         (integer:real->bool) (n:real) /\
         (real_lt:real->real->bool) (x:real) (n:real) /\
         (real_le:real->real->bool) (n:real) (y:real))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             (real_le:real->real->bool) (x:real) (n:real) /\
             (real_lt:real->real->bool) (n:real) (y:real)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,8,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP INTEGER_EXISTS_BETWEEN_ALT))),2,8,24;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "integer y")),2,3,7;
|miz}));;

let INTEGER_EXISTS_BETWEEN_ABS = Miz3_inline.prove
 (`!x y. &1 <= abs(x - y)
         ==> ?n. integer n /\ (x <= n /\ n < y \/ y <= n /\ n < x)`,
  ("@binding:Library/floor.ml:533:4:INTEGER_EXISTS_BETWEEN_ABS:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_le:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_le:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [1]
proof
  !(y:real) (x:real).
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_le:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_le:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [2]
  proof
    let y x be real;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real) (x:real) (y:real))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_sub:real->real->real) (x:real) (y:real))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_le:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_le:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [3]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_sub:real->real->real) (x:real) (y:real)) [4];
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_sub:real->real->real) (x:real) (y:real))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_le:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_le:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [5]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)1)
               ((real_sub:real->real->real) (x:real) (y:real)) [6];
        !(n:real).
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (real_le:real->real->bool) (y:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (integer:real->bool) (n:real) [7]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (x:real) [8];
          assume (real_le:real->real->bool) (y:real) (n:real) [9];
          assume (integer:real->bool) (n:real) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,10,9,8;
        !(n:real).
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (real_le:real->real->bool) (y:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (real_le:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_le:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real) [11]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (x:real) [12];
          assume (real_le:real->real->bool) (y:real) (n:real) [13];
          assume (integer:real->bool) (n:real) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,14,13,12;
        !(n:real).
            (integer:real->bool) (n:real) /\
            (real_le:real->real->bool) (y:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (integer:real->bool) (n:real) /\
                ((real_le:real->real->bool) (x:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (y:real) \/
                 (real_le:real->real->bool) (y:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (x:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,6,7,11;
        ((real_le:real->real->bool)
         ((real_add:real->real->real) (y:real)
         ((real_of_num:num->real)1))
         (x:real)
         ==> (?(n:real).
                  (integer:real->bool) (n:real) /\
                  (real_le:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real)))
        ==> (?(n:real).
                 (integer:real->bool) (n:real) /\
                 ((real_le:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real) \/
                  (real_le:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; MATCH_MP_TAC MONO_EXISTS]),4,6,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "y:real"; parse_term "x:real"] INTEGER_EXISTS_BETWEEN)),4,6,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_sub:real->real->real) (x:real) (y:real))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_neg:real->real)
        ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_le:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_le:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [17]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (x:real) (y:real)) [18];
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_neg:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_le:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_le:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [19]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)1)
               ((real_neg:real->real)
               ((real_sub:real->real->real) (x:real) (y:real))) [20];
        !(n:real).
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (real_le:real->real->bool) (x:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (integer:real->bool) (n:real) [21]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (y:real) [22];
          assume (real_le:real->real->bool) (x:real) (n:real) [23];
          assume (integer:real->bool) (n:real) [24];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),18,20,24,23,22;
        !(n:real).
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (real_le:real->real->bool) (x:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (real_le:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_le:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real) [25]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (y:real) [26];
          assume (real_le:real->real->bool) (x:real) (n:real) [27];
          assume (integer:real->bool) (n:real) [28];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),18,20,28,27,26;
        !(n:real).
            (integer:real->bool) (n:real) /\
            (real_le:real->real->bool) (x:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (integer:real->bool) (n:real) /\
                ((real_le:real->real->bool) (x:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (y:real) \/
                 (real_le:real->real->bool) (y:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (x:real)) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),18,20,21,25;
        ((real_le:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real)
         ==> (?(n:real).
                  (integer:real->bool) (n:real) /\
                  (real_le:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real)))
        ==> (?(n:real).
                 (integer:real->bool) (n:real) /\
                 ((real_le:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real) \/
                  (real_le:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; MATCH_MP_TAC MONO_EXISTS]),18,20,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "x:real"; parse_term "y:real"] INTEGER_EXISTS_BETWEEN)),18,20,30;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,19;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    (if (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real) (x:real) (y:real))
     then (real_sub:real->real->real) (x:real) (y:real)
     else (real_neg:real->real)
          ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_le:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_le:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [31]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,17;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INTEGER_EXISTS_BETWEEN_ABS_LT = Miz3_inline.prove
 (`!x y. &1 < abs(x - y)
         ==> ?n. integer n /\ (x < n /\ n < y \/ y < n /\ n < x)`,
  ("@binding:Library/floor.ml:543:4:INTEGER_EXISTS_BETWEEN_ABS_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)1)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_lt:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_lt:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [1]
proof
  !(y:real) (x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_lt:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_lt:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [2]
  proof
    let y x be real;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real) (x:real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_sub:real->real->real) (x:real) (y:real))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_lt:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_lt:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [3]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_sub:real->real->real) (x:real) (y:real)) [4];
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_sub:real->real->real) (x:real) (y:real))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_lt:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_lt:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [5]
      proof
        assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
               ((real_sub:real->real->real) (x:real) (y:real)) [6];
        !(n:real).
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (real_lt:real->real->bool) (y:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (integer:real->bool) (n:real) [7]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (x:real) [8];
          assume (real_lt:real->real->bool) (y:real) (n:real) [9];
          assume (integer:real->bool) (n:real) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,10,9,8;
        !(n:real).
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (real_lt:real->real->bool) (y:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (real_lt:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_lt:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real) [11]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (x:real) [12];
          assume (real_lt:real->real->bool) (y:real) (n:real) [13];
          assume (integer:real->bool) (n:real) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,14,13,12;
        !(n:real).
            (integer:real->bool) (n:real) /\
            (real_lt:real->real->bool) (y:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (x:real)
            ==> (integer:real->bool) (n:real) /\
                ((real_lt:real->real->bool) (x:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (y:real) \/
                 (real_lt:real->real->bool) (y:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (x:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,6,7,11;
        ((real_lt:real->real->bool)
         ((real_add:real->real->real) (y:real)
         ((real_of_num:num->real)1))
         (x:real)
         ==> (?(n:real).
                  (integer:real->bool) (n:real) /\
                  (real_lt:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real)))
        ==> (?(n:real).
                 (integer:real->bool) (n:real) /\
                 ((real_lt:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real) \/
                  (real_lt:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; MATCH_MP_TAC MONO_EXISTS]),4,6,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "y:real"; parse_term "x:real"]
     INTEGER_EXISTS_BETWEEN_LT)),4,6,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,5;
    ~(real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_sub:real->real->real) (x:real) (y:real))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_neg:real->real)
        ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_lt:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_lt:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [17]
    proof
      assume ~(real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_sub:real->real->real) (x:real) (y:real)) [18];
      (real_lt:real->real->bool) ((real_of_num:num->real)1)
      ((real_neg:real->real)
      ((real_sub:real->real->real) (x:real) (y:real)))
      ==> (?(n:real).
               (integer:real->bool) (n:real) /\
               ((real_lt:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_lt:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real))) [19]
      proof
        assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
               ((real_neg:real->real)
               ((real_sub:real->real->real) (x:real) (y:real))) [20];
        !(n:real).
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (real_lt:real->real->bool) (x:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (integer:real->bool) (n:real) [21]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (y:real) [22];
          assume (real_lt:real->real->bool) (x:real) (n:real) [23];
          assume (integer:real->bool) (n:real) [24];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),18,20,24,23,22;
        !(n:real).
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (real_lt:real->real->bool) (x:real) (n:real)
            ==> (integer:real->bool) (n:real)
            ==> (real_lt:real->real->bool) (x:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (y:real) \/
                (real_lt:real->real->bool) (y:real) (n:real) /\
                (real_lt:real->real->bool) (n:real) (x:real) [25]
        proof
          let n be real;
          assume (real_lt:real->real->bool) (n:real) (y:real) [26];
          assume (real_lt:real->real->bool) (x:real) (n:real) [27];
          assume (integer:real->bool) (n:real) [28];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),18,20,28,27,26;
        !(n:real).
            (integer:real->bool) (n:real) /\
            (real_lt:real->real->bool) (x:real) (n:real) /\
            (real_lt:real->real->bool) (n:real) (y:real)
            ==> (integer:real->bool) (n:real) /\
                ((real_lt:real->real->bool) (x:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (y:real) \/
                 (real_lt:real->real->bool) (y:real) (n:real) /\
                 (real_lt:real->real->bool) (n:real) (x:real)) [29]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),18,20,21,25;
        ((real_lt:real->real->bool)
         ((real_add:real->real->real) (x:real)
         ((real_of_num:num->real)1))
         (y:real)
         ==> (?(n:real).
                  (integer:real->bool) (n:real) /\
                  (real_lt:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real)))
        ==> (?(n:real).
                 (integer:real->bool) (n:real) /\
                 ((real_lt:real->real->bool) (x:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (y:real) \/
                  (real_lt:real->real->bool) (y:real) (n:real) /\
                  (real_lt:real->real->bool) (n:real) (x:real))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (thenl_ ANTS_TAC [ASM_REAL_ARITH_TAC; MATCH_MP_TAC MONO_EXISTS]),18,20,29;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "x:real"; parse_term "y:real"]
     INTEGER_EXISTS_BETWEEN_LT)),18,20,30;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,19;
    (real_lt:real->real->bool) ((real_of_num:num->real)1)
    (if (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real) (x:real) (y:real))
     then (real_sub:real->real->real) (x:real) (y:real)
     else (real_neg:real->real)
          ((real_sub:real->real->real) (x:real) (y:real)))
    ==> (?(n:real).
             (integer:real->bool) (n:real) /\
             ((real_lt:real->real->bool) (x:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (y:real) \/
              (real_lt:real->real->bool) (y:real) (n:real) /\
              (real_lt:real->real->bool) (n:real) (x:real))) [31]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,17;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs]),31;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More trivial theorems about real_of_int.                                  *)
(* ------------------------------------------------------------------------- *)

let REAL_OF_INT_OF_REAL = Miz3_inline.prove
 (`!x. integer(x) ==> real_of_int(int_of_real x) = x`,
  ("@binding:Library/floor.ml:557:4:REAL_OF_INT_OF_REAL:0", {miz|!(x:real).
    (integer:real->bool) (x:real)
    ==> (real_of_int:int->real) ((int_of_real:real->int) (x:real)) =
        (x:real) [1] by SIMP_TAC [int_rep];
|miz}));;

let IMAGE_REAL_OF_INT_UNIV = Miz3_inline.prove
 (`IMAGE real_of_int (:int) = integer`,
  ("@binding:Library/floor.ml:561:4:IMAGE_REAL_OF_INT_UNIV:0", {miz|(IMAGE:(int->real)->(int->bool)->real->bool) (real_of_int:int->real)
(:int) =
(integer:real->bool) [1]
proof
  !(x:real).
      (?(x':int). (x:real) = (real_of_int:int->real) (x':int)) =
      (integer:real->bool) (x:real) [2] by MESON_TAC [int_tybij];
  !(x:real).
      (?(x':int). (x:real) = (real_of_int:int->real) (x':int)) =
      ((x:real) IN (integer:real->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_UNIV]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finiteness of bounded set of integers.                                    *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INTSEG_NUM = Miz3_inline.prove
 (`!m n. {x | integer(x) /\ &m <= x /\ x <= &n} HAS_SIZE ((n + 1) - m)`,
  ("@binding:Library/floor.ml:570:4:HAS_SIZE_INTSEG_NUM:0", {miz|!(m:num) (n:num).
    {(x:real) | (integer:real->bool) (x:real) /\
                (real_le:real->real->bool)
                ((real_of_num:num->real)(m:num))
                (x:real) /\
                (real_le:real->real->bool) (x:real)
                ((real_of_num:num->real)(n:num))} HAS_SIZE
    ((n:num) + 1) - (m:num) [1]
proof
  !(n:num) (m:num).
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool)
                  ((real_of_num:num->real)(m:num))
                  (x:real) /\
                  (real_le:real->real->bool) (x:real)
                  ((real_of_num:num->real)(n:num))} HAS_SIZE
      ((n:num) + 1) - (m:num) [2]
  proof
    let n m be num;
    !(x:real).
        ((integer:real->bool) (x:real) /\
         (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
         (x:real) /\
         (real_le:real->real->bool) (x:real)
         ((real_of_num:num->real)(n:num))) =
        (?(x':num).
             (x:real) = (real_of_num:num->real)(x':num) /\
             (x':num) IN (m:num)..(n:num)) [3]
    proof
      let x be real;
      (?(k:num). (x:real) = (real_of_num:num->real)(k:num))
      ==> ((integer:real->bool) (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
           (x:real) /\
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)(n:num))) =
          (?(x':num).
               (x:real) = (real_of_num:num->real)(x':num) /\
               (x':num) IN (m:num)..(n:num)) [4]
      proof
        assume ?(k:num). (x:real) = (real_of_num:num->real)(k:num) [5];
        !(k:num).
            ((integer:real->bool) ((real_of_num:num->real)(k:num)) /\
             (real_le:real->real->bool)
             ((real_of_num:num->real)(m:num))
             ((real_of_num:num->real)(k:num)) /\
             (real_le:real->real->bool)
             ((real_of_num:num->real)(k:num))
             ((real_of_num:num->real)(n:num))) =
            (?(x:num).
                 (real_of_num:num->real)(k:num) =
                 (real_of_num:num->real)(x:num) /\
                 (x:num) IN (m:num)..(n:num)) [6]
        proof
          let k be num;
          ((m:num) <= (k:num) /\ (k:num) <= (n:num)) =
          (?(x:num). (k:num) = (x:num) /\ (x:num) IN (m:num)..(n:num)) [7]
            by REWRITE_TAC [UNWIND_THM1; IN_NUMSEG];
        qed
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; INTEGER_CLOSED; REAL_OF_NUM_EQ]),7;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (CHOOSE_THEN SUBST_ALL_TAC)),5,6;
      ~(?(k:num). (x:real) = (real_of_num:num->real)(k:num))
      ==> ((integer:real->bool) (x:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
           (x:real) /\
           (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)(n:num))) =
          (?(x':num).
               (x:real) = (real_of_num:num->real)(x':num) /\
               (x':num) IN (m:num)..(n:num)) [8]
      proof
        assume ~(?(k:num). (x:real) = (real_of_num:num->real)(k:num)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [INTEGER_POS; REAL_ARITH (parse_term "&n <= x ==> &0 <= x")]),9;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "?k. x = &k")),4,8;
    {(x:real) | (integer:real->bool) (x:real) /\
                (real_le:real->real->bool)
                ((real_of_num:num->real)(m:num))
                (x:real) /\
                (real_le:real->real->bool) (x:real)
                ((real_of_num:num->real)(n:num))} =
    (IMAGE:(num->real)->(num->bool)->real->bool)
    (real_of_num:num->real)
    ((m:num)..(n:num)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),3;
    !(x:num) (y:num).
        (x:num) IN (m:num)..(n:num) /\
        (y:num) IN (m:num)..(n:num) /\
        (real_of_num:num->real)(x:num) = (real_of_num:num->real)(y:num)
        ==> (x:num) = (y:num) [11] by SIMP_TAC [REAL_OF_NUM_EQ];
    (!(x:num) (y:num).
         (x:num) IN (m:num)..(n:num) /\
         (y:num) IN (m:num)..(n:num) /\
         (real_of_num:num->real)(x:num) =
         (real_of_num:num->real)(y:num)
         ==> (x:num) = (y:num)) /\
    (m:num)..(n:num) HAS_SIZE ((n:num) + 1) - (m:num) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_NUMSEG]),11;
    (IMAGE:(num->real)->(num->bool)->real->bool)
    (real_of_num:num->real)
    ((m:num)..(n:num)) HAS_SIZE
    ((n:num) + 1) - (m:num) [13]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),12;
  qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "{x | integer(x) /\\ &m <= x /\\ x <= &n} =\n                IMAGE real_of_num (m..n)")
  SUBST1_TAC),10,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FINITE_INTSEG = Miz3_inline.prove
 (`!a b. FINITE {x | integer(x) /\ a <= x /\ x <= b}`,
  ("@binding:Library/floor.ml:585:4:FINITE_INTSEG:0", {miz|!(a:real) (b:real).
    (FINITE:(real->bool)->bool)
    {(x:real) | (integer:real->bool) (x:real) /\
                (real_le:real->real->bool) (a:real) (x:real) /\
                (real_le:real->real->bool) (x:real) (b:real)} [1]
proof
  let a b be real;
  !(n:num).
      (real_le:real->real->bool) ((real_abs:real->real) (a:real))
      ((real_of_num:num->real)(n:num)) /\
      (real_le:real->real->bool) ((real_abs:real->real) (b:real))
      ((real_of_num:num->real)(n:num))
      ==> (FINITE:(real->bool)->bool)
          {(x:real) | (integer:real->bool) (x:real) /\
                      (real_le:real->real->bool) (a:real) (x:real) /\
                      (real_le:real->real->bool) (x:real) (b:real)} [2]
  proof
    let n be num;
    (real_le:real->real->bool) ((real_abs:real->real) (b:real))
    ((real_of_num:num->real)(n:num))
    ==> (real_le:real->real->bool) ((real_abs:real->real) (a:real))
        ((real_of_num:num->real)(n:num))
    ==> (FINITE:(real->bool)->bool)
        {(x:real) | (integer:real->bool) (x:real) /\
                    (real_le:real->real->bool) (a:real) (x:real) /\
                    (real_le:real->real->bool) (x:real) (b:real)} [3]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real) (b:real))
             ((real_of_num:num->real)(n:num)) [4];
      assume (real_le:real->real->bool)
             ((real_abs:real->real) (a:real))
             ((real_of_num:num->real)(n:num)) [5];
      !(n':num) (x:real).
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_of_num:num->real)(n:num))
          ==> (x:real) = (real_of_num:num->real)(n':num)
          ==> (x:real) IN
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num). (real_of_num:num->real)(x:num))
              (0..(n:num)) UNION
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num).
                   (real_neg:real->real)
                   ((real_of_num:num->real)(x:num)))
              (0..(n:num)) [6]
      proof
        let n' be num;
        let x be real;
        assume (real_le:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)(n:num)) [7];
        assume (x:real) = (real_of_num:num->real)(n':num) [8];
        (real_le:real->real->bool)
        ((real_abs:real->real) ((real_of_num:num->real)(n':num)))
        ((real_of_num:num->real)(n:num))
        ==> (real_of_num:num->real)(n':num) IN
            (IMAGE:(num->real)->(num->bool)->real->bool)
            (\(x:num). (real_of_num:num->real)(x:num))
            (0..(n:num)) UNION
            (IMAGE:(num->real)->(num->bool)->real->bool)
            (\(x:num).
                 (real_neg:real->real) ((real_of_num:num->real)(x:num)))
            (0..(n:num)) [9]
        proof
          assume (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_of_num:num->real)(n':num)))
                 ((real_of_num:num->real)(n:num)) [10];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n':num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)(n':num))
          ((real_of_num:num->real)(n:num)) \/
          (?(x:num).
               (real_of_num:num->real)(n':num) =
               (real_neg:real->real) ((real_of_num:num->real)(x:num)) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_of_num:num->real)(x:num)) /\
               (real_le:real->real->bool)
               ((real_of_num:num->real)(x:num))
               ((real_of_num:num->real)(n:num))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,10;
          0 <= (n':num) /\ (n':num) <= (n:num) \/
          (?(x:num).
               (real_of_num:num->real)(n':num) =
               (real_neg:real->real) ((real_of_num:num->real)(x:num)) /\
               0 <= (x:num) /\
               (x:num) <= (n:num)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),5,4,10,11;
          (?(x:num). (n':num) = (x:num) /\ (x:num) IN 0..(n:num)) \/
          (?(x:num).
               (real_of_num:num->real)(n':num) =
               (real_neg:real->real) ((real_of_num:num->real)(x:num)) /\
               (x:num) IN 0..(n:num)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; IN_NUMSEG]),5,4,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_IMAGE; REAL_OF_NUM_EQ; REAL_EQ_NEG2]),5,4,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),5,4,8,7,9;
      !(n':num) (x:real).
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_of_num:num->real)(n:num))
          ==> (x:real) =
              (real_neg:real->real) ((real_of_num:num->real)(n':num))
          ==> (x:real) IN
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num). (real_of_num:num->real)(x:num))
              (0..(n:num)) UNION
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num).
                   (real_neg:real->real)
                   ((real_of_num:num->real)(x:num)))
              (0..(n:num)) [14]
      proof
        let n' be num;
        let x be real;
        assume (real_le:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)(n:num)) [15];
        assume (x:real) =
               (real_neg:real->real) ((real_of_num:num->real)(n':num)) [16];
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_neg:real->real) ((real_of_num:num->real)(n':num))))
        ((real_of_num:num->real)(n:num))
        ==> (real_neg:real->real) ((real_of_num:num->real)(n':num)) IN
            (IMAGE:(num->real)->(num->bool)->real->bool)
            (\(x:num). (real_of_num:num->real)(x:num))
            (0..(n:num)) UNION
            (IMAGE:(num->real)->(num->bool)->real->bool)
            (\(x:num).
                 (real_neg:real->real) ((real_of_num:num->real)(x:num)))
            (0..(n:num)) [17]
        proof
          assume (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(n':num))))
                 ((real_of_num:num->real)(n:num)) [18];
          (?(x:num).
               (real_neg:real->real) ((real_of_num:num->real)(n':num)) =
               (real_of_num:num->real)(x:num) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((real_of_num:num->real)(x:num)) /\
               (real_le:real->real->bool)
               ((real_of_num:num->real)(x:num))
               ((real_of_num:num->real)(n:num))) \/
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n':num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)(n':num))
          ((real_of_num:num->real)(n:num)) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,18;
          (?(x:num).
               (real_neg:real->real) ((real_of_num:num->real)(n':num)) =
               (real_of_num:num->real)(x:num) /\
               0 <= (x:num) /\
               (x:num) <= (n:num)) \/
          0 <= (n':num) /\ (n':num) <= (n:num) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),5,4,18,19;
          (?(x:num).
               (real_neg:real->real) ((real_of_num:num->real)(n':num)) =
               (real_of_num:num->real)(x:num) /\
               (x:num) IN 0..(n:num)) \/
          (?(x:num). (n':num) = (x:num) /\ (x:num) IN 0..(n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; IN_NUMSEG]),5,4,18,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_IMAGE; REAL_OF_NUM_EQ; REAL_EQ_NEG2]),5,4,18,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),5,4,16,15,17;
      !(x:real).
          ((?(n:num). (x:real) = (real_of_num:num->real)(n:num)) \/
           (?(n:num).
                (x:real) =
                (real_neg:real->real) ((real_of_num:num->real)(n:num)))) /\
          (real_le:real->real->bool) ((real_abs:real->real) (x:real))
          ((real_of_num:num->real)(n:num))
          ==> (x:real) IN
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num). (real_of_num:num->real)(x:num))
              (0..(n:num)) UNION
              (IMAGE:(num->real)->(num->bool)->real->bool)
              (\(x:num).
                   (real_neg:real->real)
                   ((real_of_num:num->real)(x:num)))
              (0..(n:num)) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),5,4,6,14;
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)(n:num))} SUBSET
      (IMAGE:(num->real)->(num->bool)->real->bool)
      (\(x:num). (real_of_num:num->real)(x:num))
      (0..(n:num)) UNION
      (IMAGE:(num->real)->(num->bool)->real->bool)
      (\(x:num).
           (real_neg:real->real) ((real_of_num:num->real)(x:num)))
      (0..(n:num)) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INTEGER_CASES; SUBSET; IN_ELIM_THM]),5,4,22;
      (FINITE:(real->bool)->bool)
      ((IMAGE:(num->real)->(num->bool)->real->bool)
       (\(x:num). (real_of_num:num->real)(x:num))
       (0..(n:num)) UNION
       (IMAGE:(num->real)->(num->bool)->real->bool)
       (\(x:num).
            (real_neg:real->real) ((real_of_num:num->real)(x:num)))
       (0..(n:num))) /\
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)(n:num))} SUBSET
      (IMAGE:(num->real)->(num->bool)->real->bool)
      (\(x:num). (real_of_num:num->real)(x:num))
      (0..(n:num)) UNION
      (IMAGE:(num->real)->(num->bool)->real->bool)
      (\(x:num).
           (real_neg:real->real) ((real_of_num:num->real)(x:num)))
      (0..(n:num)) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG]),5,4,23;
      ?(t:real->bool).
          (FINITE:(real->bool)->bool) (t:real->bool) /\
          {(x:real) | (integer:real->bool) (x:real) /\
                      (real_le:real->real->bool)
                      ((real_abs:real->real) (x:real))
                      ((real_of_num:num->real)(n:num))} SUBSET
          (t:real->bool) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "IMAGE (\\x. &x) (0..n) UNION IMAGE (\\x. --(&x)) (0..n)")),5,4,24;
      (FINITE:(real->bool)->bool)
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)(n:num))} [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,25;
      !(x:real).
          (integer:real->bool) (x:real) /\
          (real_le:real->real->bool) (a:real) (x:real) /\
          (real_le:real->real->bool) (x:real) (b:real)
          ==> (real_le:real->real->bool)
              ((real_abs:real->real) (x:real))
              ((real_of_num:num->real)(n:num)) [27]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),5,4;
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool) (a:real) (x:real) /\
                  (real_le:real->real->bool) (x:real) (b:real)} SUBSET
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)(n:num))} [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),5,4,27;
      ((((/\) :bool->bool->bool)
        ((FINITE :(real->bool)->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((/\) :bool->bool->bool)
                 ((integer :real->bool) (x :real)))
                (((real_le :real->real->bool)
                  ((real_abs :real->real) (x :real)))
                 ((real_of_num :num->real) (n :num))))) (x :real))))))))
       ((((SUBSET) :(real->bool)->(real->bool)->bool)
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((/\) :bool->bool->bool)
                 ((integer :real->bool) (x :real)))
                ((((/\) :bool->bool->bool)
                  (((real_le :real->real->bool) (a :real)) (x :real)))
                 (((real_le :real->real->bool) (x :real)) (b :real)))))
              (x :real)))))))
        ((GSPEC :(real->bool)->real->bool)
         (\(v :real).
          (((?) :(real->bool)->bool)
           (\(x :real).
            ((((SETSPEC :real->bool->real->bool) (v :real))
              ((((/\) :bool->bool->bool)
                ((integer :real->bool) (x :real)))
               (((real_le :real->real->bool)
                 ((real_abs :real->real) (x :real)))
                ((real_of_num :num->real) (n :num))))) (x :real)))))))) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,26,28;
      ?(t:real->bool).
          (FINITE:(real->bool)->bool) (t:real->bool) /\
          {(x:real) | (integer:real->bool) (x:real) /\
                      (real_le:real->real->bool) (a:real) (x:real) /\
                      (real_le:real->real->bool) (x:real) (b:real)} SUBSET
          (t:real->bool) [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "{x | integer(x) /\\ abs(x) <= &n}")),5,4,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),5,4,30;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (?(n:num).
       (real_le:real->real->bool)
       ((real_max:real->real->real) ((real_abs:real->real) (a:real))
       ((real_abs:real->real) (b:real)))
       ((real_of_num:num->real)(n:num)))
  ==> (FINITE:(real->bool)->bool)
      {(x:real) | (integer:real->bool) (x:real) /\
                  (real_le:real->real->bool) (a:real) (x:real) /\
                  (real_le:real->real->bool) (x:real) (b:real)} [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MAX_LE; LEFT_IMP_EXISTS_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "max (abs a) (abs b)") REAL_ARCH_SIMPLE)),31;
|miz}));;

let HAS_SIZE_INTSEG_INT = Miz3_inline.prove
 (`!a b. integer a /\ integer b
         ==> {x | integer(x) /\ a <= x /\ x <= b} HAS_SIZE
             if b < a then 0 else num_of_int(int_of_real(b - a + &1))`,
  ("@binding:Library/floor.ml:604:4:HAS_SIZE_INTSEG_INT:0", {miz|!(a:real) (b:real).
    (integer:real->bool) (a:real) /\ (integer:real->bool) (b:real)
    ==> {(x:real) | (integer:real->bool) (x:real) /\
                    (real_le:real->real->bool) (a:real) (x:real) /\
                    (real_le:real->real->bool) (x:real) (b:real)} HAS_SIZE
        (if (real_lt:real->real->bool) (b:real) (a:real)
         then 0
         else (num_of_int:int->num)
              ((int_of_real:real->int)
              ((real_add:real->real->real)
               ((real_sub:real->real->real) (b:real) (a:real))
              ((real_of_num:num->real)1)))) [1]
proof
  !(b:real) (a:real).
      (integer:real->bool) (b:real)
      ==> (integer:real->bool) (a:real)
      ==> {(x:real) | (integer:real->bool) (x:real) /\
                      (real_le:real->real->bool) (a:real) (x:real) /\
                      (real_le:real->real->bool) (x:real) (b:real)} HAS_SIZE
          (if (real_lt:real->real->bool) (b:real) (a:real)
           then 0
           else (num_of_int:int->num)
                ((int_of_real:real->int)
                ((real_add:real->real->real)
                 ((real_sub:real->real->real) (b:real) (a:real))
                ((real_of_num:num->real)1)))) [2]
  proof
    let b a be real;
    assume (integer:real->bool) (b:real) [3];
    assume (integer:real->bool) (a:real) [4];
    !(c:real).
        (integer:real->bool) (c:real) /\
        (real_le:real->real->bool) (a:real) (c:real) /\
        (real_le:real->real->bool) (c:real) (b:real)
        ==> (?(x:num).
                 (real_add:real->real->real) (a:real)
                 ((real_of_num:num->real)(x:num)) =
                 (c:real)) [5]
    proof
      let c be real;
      (real_le:real->real->bool) (c:real) (b:real)
      ==> (real_le:real->real->bool) (a:real) (c:real)
      ==> (integer:real->bool) (c:real)
      ==> (?(x:num).
               (real_add:real->real->real) (a:real)
               ((real_of_num:num->real)(x:num)) =
               (c:real)) [6]
      proof
        assume (real_le:real->real->bool) (c:real) (b:real) [7];
        assume (real_le:real->real->bool) (a:real) (c:real) [8];
        assume (integer:real->bool) (c:real) [9];
        ?(x:num).
            (real_sub:real->real->real) (c:real) (a:real) =
            (real_of_num:num->real)(x:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM INTEGER_POS; REAL_SUB_LE; INTEGER_CLOSED]),4,3,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a + x:real = y <=> y - a = x")]),4,3,9,8,7,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    !(y:real).
        (integer:real->bool) (y:real) /\
        (real_le:real->real->bool) (a:real) (y:real) /\
        (real_le:real->real->bool) (y:real) (b:real)
        ==> (?(x:num).
                 (real_add:real->real->real) (a:real)
                 ((real_of_num:num->real)(x:num)) =
                 (y:real)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "c:real")),4,3,5;
    !(x:num).
        ((real_le:real->real->bool) (a:real)
         ((real_add:real->real->real) (a:real)
         ((real_of_num:num->real)(x:num))) /\
         (real_le:real->real->bool)
         ((real_add:real->real->real) (a:real)
         ((real_of_num:num->real)(x:num)))
         (b:real)) =
        (real_le:real->real->bool) ((real_of_num:num->real)(x:num))
        ((real_sub:real->real->real) (b:real) (a:real)) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    (!(y:real).
         (integer:real->bool) (y:real) /\
         (real_le:real->real->bool) (a:real) (y:real) /\
         (real_le:real->real->bool) (y:real) (b:real)
         ==> (?(x:num).
                  (real_add:real->real->real) (a:real)
                  ((real_of_num:num->real)(x:num)) =
                  (y:real))) /\
    (!(x:num).
         ((real_le:real->real->bool) (a:real)
          ((real_add:real->real->real) (a:real)
          ((real_of_num:num->real)(x:num))) /\
          (real_le:real->real->bool)
          ((real_add:real->real->real) (a:real)
          ((real_of_num:num->real)(x:num)))
          (b:real)) =
         (real_le:real->real->bool) ((real_of_num:num->real)(x:num))
         ((real_sub:real->real->real) (b:real) (a:real))) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,11,12;
    ((((/\) :bool->bool->bool)
    (((!) :(real->bool)->bool)
     (\(y :real).
      ((((==>) :bool->bool->bool)
        ((((IN) :real->(real->bool)->bool) (y :real))
         ((GSPEC :(real->bool)->real->bool)
          (\(v :real).
           (((?) :(real->bool)->bool)
            (\(x :real).
             ((((SETSPEC :real->bool->real->bool) (v :real))
               ((((/\) :bool->bool->bool)
                 ((integer :real->bool) (x :real)))
                ((((/\) :bool->bool->bool)
                  (((real_le :real->real->bool) (a :real)) (x :real)))
                 (((real_le :real->real->bool) (x :real)) (b :real)))))
              (x :real))))))))
       (((?) :(num->bool)->bool)
        (\(x :num).
         ((((=) :real->real->bool)
           ((\(n :num).
             (((real_add :real->real->real) (a :real))
              ((real_of_num :num->real) (n :num)))) (x :num)))
          (y :real))))))))
    (((!) :(num->bool)->bool)
    (\(x :num).
     ((((=) :bool->bool->bool)
       ((((IN) :real->(real->bool)->bool)
         ((\(n :num).
           (((real_add :real->real->real) (a :real))
            ((real_of_num :num->real) (n :num)))) (x :num)))
        ((GSPEC :(real->bool)->real->bool)
         (\(v :real).
          (((?) :(real->bool)->bool)
           (\(x :real).
            ((((SETSPEC :real->bool->real->bool) (v :real))
              ((((/\) :bool->bool->bool)
                ((integer :real->bool) (x :real)))
               ((((/\) :bool->bool->bool)
                 (((real_le :real->real->bool) (a :real)) (x :real)))
                (((real_le :real->real->bool) (x :real)) (b :real)))))
             (x :real))))))))
      ((((IN) :num->(num->bool)->bool) (x :num))
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             (((real_le :real->real->bool)
               ((real_of_num :num->real) (n :num)))
              (((real_sub :real->real->real) (b :real)) (a :real))))
            (n :num))))))))))) [14]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [IN_ELIM_THM; INTEGER_CLOSED])),4,3,13;
    (IMAGE:(num->real)->(num->bool)->real->bool)
    (\(n:num).
         (real_add:real->real->real) (a:real)
         ((real_of_num:num->real)(n:num)))
    {(n:num) | (real_le:real->real->bool)
               ((real_of_num:num->real)(n:num))
               ((real_sub:real->real->real) (b:real) (a:real))} =
    {(x:real) | (integer:real->bool) (x:real) /\
                (real_le:real->real->bool) (a:real) (x:real) /\
                (real_le:real->real->bool) (x:real) (b:real)} [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SURJECTIVE_IMAGE_EQ),4,3,14;
    {(x:real) | (integer:real->bool) (x:real) /\
                (real_le:real->real->bool) (a:real) (x:real) /\
                (real_le:real->real->bool) (x:real) (b:real)} =
    (IMAGE:(num->real)->(num->bool)->real->bool)
    (\(n:num).
         (real_add:real->real->real) (a:real)
         ((real_of_num:num->real)(n:num)))
    {(n:num) | (real_le:real->real->bool)
               ((real_of_num:num->real)(n:num))
               ((real_sub:real->real->real) (b:real) (a:real))} [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,15;
    (real_lt:real->real->bool) (b:real) (a:real)
    ==> {(n:num) | (real_le:real->real->bool)
                   ((real_of_num:num->real)(n:num))
                   ((real_sub:real->real->real) (b:real) (a:real))} HAS_SIZE
        0 [17]
    proof
      assume (real_lt:real->real->bool) (b:real) (a:real) [18];
      {(n:num) | (F:bool)} HAS_SIZE 0 [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [HAS_SIZE_0; EMPTY_GSPEC]),4,3,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "b < a ==> ~(&n <= b - a)")]),4,3,18,19;
    ~(real_lt:real->real->bool) (b:real) (a:real)
    ==> {(n:num) | (real_le:real->real->bool)
                   ((real_of_num:num->real)(n:num))
                   ((real_sub:real->real->real) (b:real) (a:real))} HAS_SIZE
        (num_of_int:int->num)
        ((int_of_real:real->int)
        ((real_add:real->real->real)
         ((real_sub:real->real->real) (b:real) (a:real))
        ((real_of_num:num->real)1))) [20]
    proof
      assume ~(real_lt:real->real->bool) (b:real) (a:real) [21];
      ?(m:num).
          (real_sub:real->real->real) (b:real) (a:real) =
          (real_of_num:num->real)(m:num) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INTEGER_POS; INTEGER_CLOSED; REAL_NOT_LT; REAL_SUB_LE]),4,3,21;
      !(m:num).
          {(n:num) | (real_le:real->real->bool)
                     ((real_of_num:num->real)(n:num))
                     ((real_of_num:num->real)(m:num))} HAS_SIZE
          (num_of_int:int->num)
          ((int_of_real:real->int)
          ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)1))) [23]
      proof
        let m be num;
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [REAL_OF_NUM_ADD;
  REAL_OF_NUM_LE;
  GSYM int_of_num;
  NUM_OF_INT_OF_NUM;
  HAS_SIZE_NUMSEG_LE]),4,3,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. b - a = &m") (CHOOSE_THEN SUBST1_TAC)),4,3,21,22,23;
    {(n:num) | (real_le:real->real->bool)
               ((real_of_num:num->real)(n:num))
               ((real_sub:real->real->real) (b:real) (a:real))} HAS_SIZE
    (if (real_lt:real->real->bool) (b:real) (a:real)
     then 0
     else (num_of_int:int->num)
          ((int_of_real:real->int)
          ((real_add:real->real->real)
           ((real_sub:real->real->real) (b:real) (a:real))
          ((real_of_num:num->real)1)))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,17,20;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((real_le :real->real->bool)
                       ((real_of_num :num->real) (n :num)))
                      (((real_sub :real->real->real) (b :real))
                       (a :real)))) (n :num))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      (((real_le :real->real->bool)
                        ((real_of_num :num->real) (n :num)))
                       (((real_sub :real->real->real) (b :real))
                        (a :real)))) (n :num))))))))
              ((((=) :real->real->bool)
                ((\(n :num).
                  (((real_add :real->real->real) (a :real))
                   ((real_of_num :num->real) (n :num)))) (x :num)))
               ((\(n :num).
                 (((real_add :real->real->real) (a :real))
                  ((real_of_num :num->real) (n :num)))) (y :num))))))
           ((((=) :num->num->bool) (x :num)) (y :num))))))))
     ((((HAS_SIZE) :(num->bool)->num->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             (((real_le :real->real->bool)
               ((real_of_num :num->real) (n :num)))
              (((real_sub :real->real->real) (b :real)) (a :real))))
            (n :num)))))))
      ((((COND :bool->num->num->num)
         (((real_lt :real->real->bool) (b :real)) (a :real)))
        ((NUMERAL :num->num) (_0 :num)))
       ((num_of_int :int->num)
        ((int_of_real :real->int)
         (((real_add :real->real->real)
           (((real_sub :real->real->real) (b :real)) (a :real)))
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [25]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [REAL_EQ_ADD_LCANCEL; REAL_OF_NUM_EQ])),4,3,24;
    (IMAGE:(num->real)->(num->bool)->real->bool)
    (\(n:num).
         (real_add:real->real->real) (a:real)
         ((real_of_num:num->real)(n:num)))
    {(n:num) | (real_le:real->real->bool)
               ((real_of_num:num->real)(n:num))
               ((real_sub:real->real->real) (b:real) (a:real))} HAS_SIZE
    (if (real_lt:real->real->bool) (b:real) (a:real)
     then 0
     else (num_of_int:int->num)
          ((int_of_real:real->int)
          ((real_add:real->real->real)
           ((real_sub:real->real->real) (b:real) (a:real))
          ((real_of_num:num->real)1)))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),4,3,25;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | integer(x) /\\ a <= x /\\ x <= b} =\n    IMAGE (\\n. a + &n) {n | &n <= b - a}")
  SUBST1_TAC),4,3,16,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CARD_INTSEG_INT = Miz3_inline.prove
 (`!a b. integer a /\ integer b
         ==> CARD {x | integer(x) /\ a <= x /\ x <= b} =
             if b < a then 0 else num_of_int(int_of_real(b - a + &1))`,
  ("@binding:Library/floor.ml:630:4:CARD_INTSEG_INT:0", {miz|!(a:real) (b:real).
    (integer:real->bool) (a:real) /\ (integer:real->bool) (b:real)
    ==> (CARD:(real->bool)->num)
        {(x:real) | (integer:real->bool) (x:real) /\
                    (real_le:real->real->bool) (a:real) (x:real) /\
                    (real_le:real->real->bool) (x:real) (b:real)} =
        (if (real_lt:real->real->bool) (b:real) (a:real)
         then 0
         else (num_of_int:int->num)
              ((int_of_real:real->int)
              ((real_add:real->real->real)
               ((real_sub:real->real->real) (b:real) (a:real))
              ((real_of_num:num->real)1)))) [1]
proof
  !(b:real) (a:real).
      (integer:real->bool) (a:real) /\ (integer:real->bool) (b:real)
      ==> (CARD:(real->bool)->num)
          {(x:real) | (integer:real->bool) (x:real) /\
                      (real_le:real->real->bool) (a:real) (x:real) /\
                      (real_le:real->real->bool) (x:real) (b:real)} =
          (if (real_lt:real->real->bool) (b:real) (a:real)
           then 0
           else (num_of_int:int->num)
                ((int_of_real:real->int)
                ((real_add:real->real->real)
                 ((real_sub:real->real->real) (b:real) (a:real))
                ((real_of_num:num->real)1)))) [2]
  proof
    let b a be real;
    ((((==>) :bool->bool->bool)
    ((((HAS_SIZE) :(real->bool)->num->bool)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(real->bool)->bool)
         (\(x :real).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((((/\) :bool->bool->bool)
              ((integer :real->bool) (x :real)))
             ((((/\) :bool->bool->bool)
               (((real_le :real->real->bool) (a :real)) (x :real)))
              (((real_le :real->real->bool) (x :real)) (b :real)))))
           (x :real)))))))
     ((((COND :bool->num->num->num)
        (((real_lt :real->real->bool) (b :real)) (a :real)))
       ((NUMERAL :num->num) (_0 :num)))
      ((num_of_int :int->num)
       ((int_of_real :real->int)
        (((real_add :real->real->real)
          (((real_sub :real->real->real) (b :real)) (a :real)))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
    ((((=) :num->num->bool)
     ((CARD :(real->bool)->num)
      ((GSPEC :(real->bool)->real->bool)
       (\(v :real).
        (((?) :(real->bool)->bool)
         (\(x :real).
          ((((SETSPEC :real->bool->real->bool) (v :real))
            ((((/\) :bool->bool->bool)
              ((integer :real->bool) (x :real)))
             ((((/\) :bool->bool->bool)
               (((real_le :real->real->bool) (a :real)) (x :real)))
              (((real_le :real->real->bool) (x :real)) (b :real)))))
           (x :real))))))))
    ((((COND :bool->num->num->num)
       (((real_lt :real->real->bool) (b :real)) (a :real)))
      ((NUMERAL :num->num) (_0 :num)))
     ((num_of_int :int->num)
      ((int_of_real :real->int)
       (((real_add :real->real->real)
         (((real_sub :real->real->real) (b :real)) (a :real)))
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [3]
      by SIMP_TAC [HAS_SIZE];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_SIZE_INTSEG_INT))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_CARD_INTSEG_INT = Miz3_inline.prove
 (`!a b. integer a /\ integer b
         ==> &(CARD {x | integer(x) /\ a <= x /\ x <= b}) =
             if b < a then &0 else b - a + &1`,
  ("@binding:Library/floor.ml:638:4:REAL_CARD_INTSEG_INT:0", {miz|!(a:real) (b:real).
    (integer:real->bool) (a:real) /\ (integer:real->bool) (b:real)
    ==> (real_of_num:num->real)((CARD:(real->bool)->num)
                               {(x:real) | (integer:real->bool)
                                           (x:real) /\
                                           (real_le:real->real->bool)
                                           (a:real)
                                           (x:real) /\
                                           (real_le:real->real->bool)
                                           (x:real)
                                           (b:real)}) =
        (if (real_lt:real->real->bool) (b:real) (a:real)
         then (real_of_num:num->real)0
         else (real_add:real->real->real)
              ((real_sub:real->real->real) (b:real) (a:real))
              ((real_of_num:num->real)1)) [1]
proof
  !(b:real) (a:real).
      (integer:real->bool) (b:real)
      ==> (integer:real->bool) (a:real)
      ==> (real_of_num:num->real)((CARD:(real->bool)->num)
                                 {(x:real) | (integer:real->bool)
                                             (x:real) /\
                                             (real_le:real->real->bool)
                                             (a:real)
                                             (x:real) /\
                                             (real_le:real->real->bool)
                                             (x:real)
                                             (b:real)}) =
          (if (real_lt:real->real->bool) (b:real) (a:real)
           then (real_of_num:num->real)0
           else (real_add:real->real->real)
                ((real_sub:real->real->real) (b:real) (a:real))
                ((real_of_num:num->real)1)) [2]
  proof
    let b a be real;
    assume (integer:real->bool) (b:real) [3];
    assume (integer:real->bool) (a:real) [4];
    (real_lt:real->real->bool) (b:real) (a:real)
    ==> (real_of_num:num->real)0 =
        (if (T:bool)
         then (real_of_num:num->real)0
         else (real_add:real->real->real)
              ((real_sub:real->real->real) (b:real) (a:real))
              ((real_of_num:num->real)1)) [5]
    proof
      assume (real_lt:real->real->bool) (b:real) (a:real) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_OF_INT_OF_REAL]),4,3,6;
    ~(real_lt:real->real->bool) (b:real) (a:real)
    ==> (real_of_num:num->real)((num_of_int:int->num)
                               ((int_of_real:real->int)
                               ((real_add:real->real->real)
                                ((real_sub:real->real->real) (b:real)
                                (a:real))
                               ((real_of_num:num->real)1)))) =
        (if (F:bool)
         then (real_of_num:num->real)0
         else (real_add:real->real->real)
              ((real_sub:real->real->real) (b:real) (a:real))
              ((real_of_num:num->real)1)) [7]
    proof
      assume ~(real_lt:real->real->bool) (b:real) (a:real) [8];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),4,3,8;
      (int_le:int->int->bool) ((int_of_num:num->int)0)
      ((int_of_real:real->int)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1))) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [int_le; int_of_num_th; REAL_OF_INT_OF_REAL; INTEGER_CLOSED]),4,3,8,9;
      (integer:real->bool)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INTEGER_CLOSED]),4,3,8;
      (real_of_int:int->real)
      ((int_of_real:real->int)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1))) =
      (real_add:real->real->real)
      ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_OF_INT_OF_REAL),4,3,8,11;
      (int_of_num:num->int)((num_of_int:int->num)
                           ((int_of_real:real->int)
                           ((real_add:real->real->real)
                            ((real_sub:real->real->real) (b:real)
                            (a:real))
                           ((real_of_num:num->real)1)))) =
      (int_of_real:real->int)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1))
      ==> (real_of_int:int->real)
          ((int_of_num:num->int)((num_of_int:int->num)
                                ((int_of_real:real->int)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real) (b:real)
                                 (a:real))
                                ((real_of_num:num->real)1))))) =
          (real_add:real->real->real)
          ((real_sub:real->real->real) (b:real) (a:real))
          ((real_of_num:num->real)1) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,8,12;
      ((int_le:int->int->bool) ((int_of_num:num->int)0)
       ((int_of_real:real->int)
       ((real_add:real->real->real)
        ((real_sub:real->real->real) (b:real) (a:real))
       ((real_of_num:num->real)1)))
       ==> (int_of_num:num->int)((num_of_int:int->num)
                                ((int_of_real:real->int)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real) (b:real)
                                 (a:real))
                                ((real_of_num:num->real)1)))) =
           (int_of_real:real->int)
           ((real_add:real->real->real)
            ((real_sub:real->real->real) (b:real) (a:real))
           ((real_of_num:num->real)1)))
      ==> (real_of_int:int->real)
          ((int_of_num:num->int)((num_of_int:int->num)
                                ((int_of_real:real->int)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real) (b:real)
                                 (a:real))
                                ((real_of_num:num->real)1))))) =
          (real_add:real->real->real)
          ((real_sub:real->real->real) (b:real) (a:real))
          ((real_of_num:num->real)1) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,8,10,13;
      (real_of_int:int->real)
      ((int_of_num:num->int)((num_of_int:int->num)
                            ((int_of_real:real->int)
                            ((real_add:real->real->real)
                             ((real_sub:real->real->real) (b:real)
                             (a:real))
                            ((real_of_num:num->real)1))))) =
      (real_add:real->real->real)
      ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1) [15] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (W
  ((o)
     ((o)
        ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) INT_OF_NUM_OF_INT)) rand)
        lhand) snd)),4,3,8,14;
      (real_of_num:num->real)((num_of_int:int->num)
                             ((int_of_real:real->int)
                             ((real_add:real->real->real)
                              ((real_sub:real->real->real) (b:real)
                              (a:real))
                             ((real_of_num:num->real)1)))) =
      (real_add:real->real->real)
      ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)1) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM int_of_num_th]),4,3,8,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_INT_OF_REAL]),4,3,8,16;
    (real_of_num:num->real)(if (real_lt:real->real->bool) (b:real)
                               (a:real)
                            then 0
                            else (num_of_int:int->num)
                                 ((int_of_real:real->int)
                                 ((real_add:real->real->real)
                                  ((real_sub:real->real->real) (b:real)
                                  (a:real))
                                 ((real_of_num:num->real)1)))) =
    (if (real_lt:real->real->bool) (b:real) (a:real)
     then (real_of_num:num->real)0
     else (real_add:real->real->real)
          ((real_sub:real->real->real) (b:real) (a:real))
          ((real_of_num:num->real)1)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CARD_INTSEG_INT]),4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Yet set of all integers or rationals is infinite.                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_INTEGER = Miz3_inline.prove
 (`INFINITE integer`,
  ("@binding:Library/floor.ml:657:4:INFINITE_INTEGER:0", {miz|(INFINITE:(real->bool)->bool) (integer:real->bool) [1]
proof
  (INFINITE:(real->bool)->bool)
  ((IMAGE:(num->real)->(num->bool)->real->bool) (real_of_num:num->real)
  (:num)) [2]
    by SIMP_TAC [INFINITE_IMAGE_INJ; REAL_OF_NUM_EQ; num_INFINITE];
  !(x:num). (real_of_num:num->real)(x:num) IN (integer:real->bool) [3]
    by REWRITE_TAC [IN; INTEGER_CLOSED];
  (IMAGE:(num->real)->(num->bool)->real->bool) (real_of_num:num->real)
  (:num) SUBSET
  (integer:real->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV]),3;
  (FINITE:(real->bool)->bool) (integer:real->bool)
  ==> (FINITE:(real->bool)->bool)
      ((IMAGE:(num->real)->(num->bool)->real->bool)
       (real_of_num:num->real)
      (:num)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET)),4;
  (INFINITE:(real->bool)->bool)
  ((IMAGE:(num->real)->(num->bool)->real->bool) (real_of_num:num->real)
  (:num))
  ==> (INFINITE:(real->bool)->bool) (integer:real->bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE; CONTRAPOS_THM]),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "INFINITE(IMAGE real_of_num (:num))") MP_TAC),2,6;
|miz}));;

let INFINITE_RATIONAL = Miz3_inline.prove
 (`INFINITE rational`,
  ("@binding:Library/floor.ml:666:4:INFINITE_RATIONAL:0", {miz|(INFINITE:(real->bool)->bool) (rational:real->bool) [1]
proof
  (integer:real->bool) SUBSET (rational:real->bool) [2]
    by REWRITE_TAC [SUBSET; IN; RATIONAL_INTEGER];
  (FINITE:(real->bool)->bool) (rational:real->bool)
  ==> (FINITE:(real->bool)->bool) (integer:real->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET)),2;
  (INFINITE:(real->bool)->bool) (integer:real->bool)
  ==> (INFINITE:(real->bool)->bool) (rational:real->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INFINITE; CONTRAPOS_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC INFINITE_INTEGER),4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Arbitrarily good rational approximations.                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_RATIONAL_APPROXIMATION_STRADDLE = Miz3_inline.prove
 (`!p x e. &0 < e /\ &1 < p
           ==> ?n q r. integer q /\ integer r /\
                       q / p pow n < x /\ x < r / p pow n /\
                       abs(q / p pow n - r / p pow n) < e`,
  ("@binding:Library/floor.ml:677:4:PADIC_RATIONAL_APPROXIMATION_STRADDLE:0", {miz|!(p:real) (x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real)
    ==> (?(n:num) (q:real) (r:real).
             (integer:real->bool) (q:real) /\
             (integer:real->bool) (r:real) /\
             (real_lt:real->real->bool)
             ((real_div:real->real->real) (q:real)
             ((real_pow:real->num->real) (p:real) (n:num)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) (q:real)
              ((real_pow:real->num->real) (p:real) (n:num)))
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num)))))
             (e:real)) [1]
proof
  !(x:real) (p:real) (e:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
      ==> (?(n:num) (q:real) (r:real).
               (integer:real->bool) (q:real) /\
               (integer:real->bool) (r:real) /\
               (real_lt:real->real->bool)
               ((real_div:real->real->real) (q:real)
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) (q:real)
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [2]
  proof
    let x p e be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (p:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [4];
    !(n:num).
        (real_lt:real->real->bool) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (p:real) (n:num))
        (e:real))
        ==> (?(q:real) (r:real).
                 (integer:real->bool) (q:real) /\
                 (integer:real->bool) (r:real) /\
                 (real_lt:real->real->bool)
                 ((real_div:real->real->real) (q:real)
                 ((real_pow:real->num->real) (p:real) (n:num)))
                 (x:real) /\
                 (real_lt:real->real->bool) (x:real)
                 ((real_div:real->real->real) (r:real)
                 ((real_pow:real->num->real) (p:real) (n:num))) /\
                 (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_div:real->real->real) (q:real)
                  ((real_pow:real->num->real) (p:real) (n:num)))
                 ((real_div:real->real->real) (r:real)
                 ((real_pow:real->num->real) (p:real) (n:num)))))
                 (e:real)) [5]
    proof
      let n be num;
      (real_lt:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_pow:real->num->real) (p:real) (n:num)))
      (e:real)
      ==> (?(q:real) (r:real).
               (integer:real->bool) (q:real) /\
               (integer:real->bool) (r:real) /\
               (real_lt:real->real->bool)
               ((real_div:real->real->real) (q:real)
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) (q:real)
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [6]
      proof
        assume (real_lt:real->real->bool)
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_pow:real->num->real) (p:real) (n:num)))
               (e:real) [7];
        (integer:real->bool)
        ((floor:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (p:real) (n:num))
        (x:real))) /\
        (real_le:real->real->bool)
        ((floor:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (p:real) (n:num))
        (x:real)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (p:real) (n:num))
        (x:real)) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (p:real) (n:num))
        (x:real))
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1))
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real)
             ((floor:real->real)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (p:real) (n:num))
             (x:real)))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (p:real) (n:num))) /\
            (real_lt:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (p:real) (n:num)))
            ((real_add:real->real->real)
             ((floor:real->real)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (p:real) (n:num))
             (x:real)))
            ((real_of_num:num->real)1)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),4,3,7;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num)))
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p pow n * x:real") FLOOR)),4,3,7,8;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num)))
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (real_lt:real->real->bool)
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) ((real_abs:real->real) (p:real))
        (n:num)))
        (e:real) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "&1 < p ==> abs p = p")]),4,3,7,9;
        (real_lt:real->real->bool)
        ((real_sub:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1))
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (p:real) (n:num)))
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) (p:real) (n:num))))
        (e:real) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NUM]),4,3,7,10;
        (integer:real->bool)
        ((real_sub:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (integer:real->bool)
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (real_lt:real->real->bool)
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (p:real) (n:num))
          (x:real)))
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real) (p:real) (n:num)))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (p:real) (n:num))
          (x:real)))
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real) (p:real) (n:num))) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)2)
        ((real_pow:real->num->real) (p:real) (n:num))))
        (e:real) [12] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [FLOOR;
  INTEGER_CLOSED;
  REAL_LT_LDIV_EQ;
  REAL_LT_RDIV_EQ;
  REAL_POW_LT;
  REAL_ARITH (parse_term "&1 < p ==> &0 < p")]),4,3,7,11;
        (integer:real->bool)
        ((real_sub:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (integer:real->bool)
        ((real_add:real->real->real)
         ((floor:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (x:real)))
        ((real_of_num:num->real)1)) /\
        (real_lt:real->real->bool)
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (p:real) (n:num))
          (x:real)))
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real) (p:real) (n:num)))
        (x:real) /\
        (real_lt:real->real->bool) (x:real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (p:real) (n:num))
          (x:real)))
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real) (p:real) (n:num))) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((floor:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) (p:real) (n:num))
           (x:real)))
          ((real_of_num:num->real)1))
         ((real_pow:real->num->real) (p:real) (n:num)))
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((floor:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (p:real) (n:num))
          (x:real)))
         ((real_of_num:num->real)1))
        ((real_pow:real->num->real) (p:real) (n:num)))))
        (e:real) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "abs((x - &1) / p - (x + &1) / p) = abs(&2 / p)")]),4,3,7,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "floor(p pow n * x) - &1";
  parse_term "floor(p pow n * x) + &1"]),4,3,7,13;
      (real_lt:real->real->bool) ((real_of_num:num->real)2)
      ((real_mul:real->real->real) (e:real)
      ((real_pow:real->num->real) (p:real) (n:num)))
      ==> (?(q:real) (r:real).
               (integer:real->bool) (q:real) /\
               (integer:real->bool) (r:real) /\
               (real_lt:real->real->bool)
               ((real_div:real->real->real) (q:real)
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) (q:real)
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real) (r:real)
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_LT_LDIV_EQ;
  REAL_POW_LT;
  REAL_ARITH (parse_term "&1 < p ==> &0 < p")]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [REAL_MUL_SYM]),4,3,14;
    (?(n:num).
         (real_lt:real->real->bool) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) (p:real) (n:num))
         (e:real)))
    ==> (?(n:num) (q:real) (r:real).
             (integer:real->bool) (q:real) /\
             (integer:real->bool) (r:real) /\
             (real_lt:real->real->bool)
             ((real_div:real->real->real) (q:real)
             ((real_pow:real->num->real) (p:real) (n:num)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) (q:real)
              ((real_pow:real->num->real) (p:real) (n:num)))
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num)))))
             (e:real)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,5;
    ((real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real)
     ==> (?(n:num).
              (real_lt:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)2)
              (e:real))
              ((real_pow:real->num->real) (p:real) (n:num))))
    ==> (?(n:num) (q:real) (r:real).
             (integer:real->bool) (q:real) /\
             (integer:real->bool) (r:real) /\
             (real_lt:real->real->bool)
             ((real_div:real->real->real) (q:real)
             ((real_pow:real->num->real) (p:real) (n:num)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) (q:real)
              ((real_pow:real->num->real) (p:real) (n:num)))
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) (p:real) (n:num)))))
             (e:real)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_LT_LDIV_EQ]),4,3,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPECL [parse_term "p:real"; parse_term "&2 / e:real"] REAL_ARCH_POW)),4,3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PADIC_RATIONAL_APPROXIMATION_STRADDLE_POS,
    PADIC_RATIONAL_APPROXIMATION_STRADDLE_POS_LE = ((Miz3_inline.theorem "@binding:Library/floor.ml:699:4:PADIC_RATIONAL_APPROXIMATION_STRADDLE_POS:0" {miz|!(p:real) (x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num) (q:num) (r:num).
             (real_lt:real->real->bool)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(q:num))
             ((real_pow:real->num->real) (p:real) (n:num)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(r:num))
             ((real_pow:real->num->real) (p:real) (n:num))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(q:num))
              ((real_pow:real->num->real) (p:real) (n:num)))
             ((real_div:real->real->real)
              ((real_of_num:num->real)(r:num))
             ((real_pow:real->num->real) (p:real) (n:num)))))
             (e:real)) [1]
proof
  !(x:real) (p:real) (e:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          (p:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
      ==> (?(n:num) (q:num) (r:num).
               (real_lt:real->real->bool)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [2]
  proof
    let x p e be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (p:real) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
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
                                                  (then_
                                                     (then_
                                                        (then_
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
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    (parse_term
                                                                    "&0 < p /\\ &0 <= p")
                                                                    STRIP_ASSUME_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    parse_term
                                                                    "p:real";
                                                                    parse_term
                                                                    "x:real";
                                                                    parse_term
                                                                    "e:real"]
                                                                    PADIC_RATIONAL_APPROXIMATION_STRADDLE)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    (parse_term
                                                                    "n:num")))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_LDIV_EQ;
                                                                    REAL_LT_RDIV_EQ;
                                                                    REAL_POW_LT;
                                                                    REAL_LE_LDIV_EQ;
                                                                    REAL_LE_RDIV_EQ;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    parse_term
                                                                    "q:real";
                                                                    parse_term
                                                                    "r:real"]))
                                                                    STRIP_TAC)
                                                                    (
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    (parse_term
                                                                    "r:real")
                                                                    integer)))
                                                                 (MP_TAC
                                                                    (
                                                                    ISPEC
                                                                    (parse_term
                                                                    "max q (&0)")
                                                                    integer)))
                                                              (ASM_SIMP_TAC
                                                                 [INTEGER_CLOSED]))
                                                           (REWRITE_TAC
                                                              [IMP_IMP;
                                                              LEFT_AND_EXISTS_THM]))
                                                        (REWRITE_TAC
                                                           [RIGHT_AND_EXISTS_THM]))
                                                     (MATCH_MP_TAC
                                                        MONO_EXISTS))
                                                  (X_GEN_TAC
                                                     (parse_term "a:num")))
                                               (MATCH_MP_TAC MONO_EXISTS))
                                            (X_GEN_TAC (parse_term "b:num")))
                                         (REWRITE_TAC
                                            [REAL_ARITH
                                               (parse_term
                                                  "abs(max q (&0)) = max q (&0)")]))
                                      (SUBGOAL_THEN (parse_term "&0 < r")
                                         ASSUME_TAC))
                                   [then_
                                      (then_
                                         (then_
                                            (then_
                                               (FIRST_X_ASSUM
                                                  ((o) MATCH_MP_TAC
                                                     (MATCH_MP
                                                        (REAL_ARITH
                                                           (parse_term
                                                              "a < r ==> &0 <= a ==> &0 < r")))))
                                               (MATCH_MP_TAC REAL_LE_MUL))
                                            (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                                         (MATCH_MP_TAC REAL_POW_LE))
                                      ASM_REAL_ARITH_TAC;
                                   ASM_SIMP_TAC
                                     [REAL_ARITH
                                        (parse_term "&0 < r ==> abs r = r")]])
                                (DISCH_THEN
                                   (CONJUNCTS_THEN ((o) SUBST1_TAC SYM))))
                             (REWRITE_TAC
                                [REAL_ARITH
                                   (parse_term
                                      "max q (&0) = if &0 <= q then q else &0")]))
                          COND_CASES_TAC) (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                    (ASM_SIMP_TAC
                       [REAL_LE_MUL; REAL_LT_MUL; REAL_POW_LE; REAL_POW_LT]))
                 (FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (REAL_ARITH
                             (parse_term
                                "abs(q - r) < e ==> &0 < --q /\\ z = &0 /\\ &0 < r\n    ==> abs(z - r) < e"))))))
              (ASM_SIMP_TAC [REAL_LT_DIV; REAL_POW_LT]))
           (REWRITE_TAC [real_div; REAL_MUL_LZERO; GSYM REAL_MUL_LNEG]))
        (MATCH_MP_TAC REAL_LT_MUL))
     (ASM_SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT])) ASM_REAL_ARITH_TAC),5,4,3;
  !(x:real) (p:real) (e:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          (p:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
      ==> (?(n:num) (q:num) (r:num).
               (real_le:real->real->bool)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [6]
  proof
    let x p e be real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [7];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (p:real) [8];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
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
                                                  (then_
                                                     (then_
                                                        (then_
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
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    (parse_term
                                                                    "&0 < p /\\ &0 <= p")
                                                                    STRIP_ASSUME_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    parse_term
                                                                    "p:real";
                                                                    parse_term
                                                                    "x:real";
                                                                    parse_term
                                                                    "e:real"]
                                                                    PADIC_RATIONAL_APPROXIMATION_STRADDLE)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    (parse_term
                                                                    "n:num")))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_LDIV_EQ;
                                                                    REAL_LT_RDIV_EQ;
                                                                    REAL_POW_LT;
                                                                    REAL_LE_LDIV_EQ;
                                                                    REAL_LE_RDIV_EQ;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    parse_term
                                                                    "q:real";
                                                                    parse_term
                                                                    "r:real"]))
                                                                    STRIP_TAC)
                                                                    (
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    (parse_term
                                                                    "r:real")
                                                                    integer)))
                                                                 (MP_TAC
                                                                    (
                                                                    ISPEC
                                                                    (parse_term
                                                                    "max q (&0)")
                                                                    integer)))
                                                              (ASM_SIMP_TAC
                                                                 [INTEGER_CLOSED]))
                                                           (REWRITE_TAC
                                                              [IMP_IMP;
                                                              LEFT_AND_EXISTS_THM]))
                                                        (REWRITE_TAC
                                                           [RIGHT_AND_EXISTS_THM]))
                                                     (MATCH_MP_TAC
                                                        MONO_EXISTS))
                                                  (X_GEN_TAC
                                                     (parse_term "a:num")))
                                               (MATCH_MP_TAC MONO_EXISTS))
                                            (X_GEN_TAC (parse_term "b:num")))
                                         (REWRITE_TAC
                                            [REAL_ARITH
                                               (parse_term
                                                  "abs(max q (&0)) = max q (&0)")]))
                                      (SUBGOAL_THEN (parse_term "&0 < r")
                                         ASSUME_TAC))
                                   [then_
                                      (then_
                                         (then_
                                            (then_
                                               (FIRST_X_ASSUM
                                                  ((o) MATCH_MP_TAC
                                                     (MATCH_MP
                                                        (REAL_ARITH
                                                           (parse_term
                                                              "a < r ==> &0 <= a ==> &0 < r")))))
                                               (MATCH_MP_TAC REAL_LE_MUL))
                                            (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                                         (MATCH_MP_TAC REAL_POW_LE))
                                      ASM_REAL_ARITH_TAC;
                                   ASM_SIMP_TAC
                                     [REAL_ARITH
                                        (parse_term "&0 < r ==> abs r = r")]])
                                (DISCH_THEN
                                   (CONJUNCTS_THEN ((o) SUBST1_TAC SYM))))
                             (REWRITE_TAC
                                [REAL_ARITH
                                   (parse_term
                                      "max q (&0) = if &0 <= q then q else &0")]))
                          COND_CASES_TAC) (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                    (ASM_SIMP_TAC
                       [REAL_LE_MUL; REAL_LT_MUL; REAL_POW_LE; REAL_POW_LT]))
                 (FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (REAL_ARITH
                             (parse_term
                                "abs(q - r) < e ==> &0 < --q /\\ z = &0 /\\ &0 < r\n    ==> abs(z - r) < e"))))))
              (ASM_SIMP_TAC [REAL_LT_DIV; REAL_POW_LT]))
           (REWRITE_TAC [real_div; REAL_MUL_LZERO; GSYM REAL_MUL_LNEG]))
        (MATCH_MP_TAC REAL_LT_MUL))
     (ASM_SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT])) ASM_REAL_ARITH_TAC),9,8,7;
  (!(p:real) (x:real) (e:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> (?(n:num) (q:num) (r:num).
                (real_lt:real->real->bool)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(q:num))
                 ((real_pow:real->num->real) (p:real) (n:num)))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num)))))
                (e:real))) /\
  (!(p:real) (x:real) (e:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> (?(n:num) (q:num) (r:num).
                (real_le:real->real->bool)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(q:num))
                 ((real_pow:real->num->real) (p:real) (n:num)))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num)))))
                (e:real))) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!p x e. &0 < e /\\ &1 < p /\\ &0 < x\n            ==> ?n q r. &q / p pow n < x /\\ x < &r / p pow n /\\\n                        abs(&q / p pow n - &r / p pow n) < e) /\\\n   (!p x e. &0 < e /\\ &1 < p /\\ &0 <= x\n           ==> ?n q r. &q / p pow n <= x /\\ x < &r / p pow n /\\\n                       abs(&q / p pow n - &r / p pow n) < e)") (ACCEPT_TAC o CONJUNCT1)),10;
|miz}),(Miz3_inline.theorem "@binding:Library/floor.ml:700:4:PADIC_RATIONAL_APPROXIMATION_STRADDLE_POS_LE:0" {miz|!(p:real) (x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (?(n:num) (q:num) (r:num).
             (real_le:real->real->bool)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(q:num))
             ((real_pow:real->num->real) (p:real) (n:num)))
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)(r:num))
             ((real_pow:real->num->real) (p:real) (n:num))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real)
               ((real_of_num:num->real)(q:num))
              ((real_pow:real->num->real) (p:real) (n:num)))
             ((real_div:real->real->real)
              ((real_of_num:num->real)(r:num))
             ((real_pow:real->num->real) (p:real) (n:num)))))
             (e:real)) [1]
proof
  !(x:real) (p:real) (e:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          (p:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
      ==> (?(n:num) (q:num) (r:num).
               (real_lt:real->real->bool)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [2]
  proof
    let x p e be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (p:real) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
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
                                                  (then_
                                                     (then_
                                                        (then_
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
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    (parse_term
                                                                    "&0 < p /\\ &0 <= p")
                                                                    STRIP_ASSUME_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    parse_term
                                                                    "p:real";
                                                                    parse_term
                                                                    "x:real";
                                                                    parse_term
                                                                    "e:real"]
                                                                    PADIC_RATIONAL_APPROXIMATION_STRADDLE)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    (parse_term
                                                                    "n:num")))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_LDIV_EQ;
                                                                    REAL_LT_RDIV_EQ;
                                                                    REAL_POW_LT;
                                                                    REAL_LE_LDIV_EQ;
                                                                    REAL_LE_RDIV_EQ;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    parse_term
                                                                    "q:real";
                                                                    parse_term
                                                                    "r:real"]))
                                                                    STRIP_TAC)
                                                                    (
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    (parse_term
                                                                    "r:real")
                                                                    integer)))
                                                                 (MP_TAC
                                                                    (
                                                                    ISPEC
                                                                    (parse_term
                                                                    "max q (&0)")
                                                                    integer)))
                                                              (ASM_SIMP_TAC
                                                                 [INTEGER_CLOSED]))
                                                           (REWRITE_TAC
                                                              [IMP_IMP;
                                                              LEFT_AND_EXISTS_THM]))
                                                        (REWRITE_TAC
                                                           [RIGHT_AND_EXISTS_THM]))
                                                     (MATCH_MP_TAC
                                                        MONO_EXISTS))
                                                  (X_GEN_TAC
                                                     (parse_term "a:num")))
                                               (MATCH_MP_TAC MONO_EXISTS))
                                            (X_GEN_TAC (parse_term "b:num")))
                                         (REWRITE_TAC
                                            [REAL_ARITH
                                               (parse_term
                                                  "abs(max q (&0)) = max q (&0)")]))
                                      (SUBGOAL_THEN (parse_term "&0 < r")
                                         ASSUME_TAC))
                                   [then_
                                      (then_
                                         (then_
                                            (then_
                                               (FIRST_X_ASSUM
                                                  ((o) MATCH_MP_TAC
                                                     (MATCH_MP
                                                        (REAL_ARITH
                                                           (parse_term
                                                              "a < r ==> &0 <= a ==> &0 < r")))))
                                               (MATCH_MP_TAC REAL_LE_MUL))
                                            (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                                         (MATCH_MP_TAC REAL_POW_LE))
                                      ASM_REAL_ARITH_TAC;
                                   ASM_SIMP_TAC
                                     [REAL_ARITH
                                        (parse_term "&0 < r ==> abs r = r")]])
                                (DISCH_THEN
                                   (CONJUNCTS_THEN ((o) SUBST1_TAC SYM))))
                             (REWRITE_TAC
                                [REAL_ARITH
                                   (parse_term
                                      "max q (&0) = if &0 <= q then q else &0")]))
                          COND_CASES_TAC) (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                    (ASM_SIMP_TAC
                       [REAL_LE_MUL; REAL_LT_MUL; REAL_POW_LE; REAL_POW_LT]))
                 (FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (REAL_ARITH
                             (parse_term
                                "abs(q - r) < e ==> &0 < --q /\\ z = &0 /\\ &0 < r\n    ==> abs(z - r) < e"))))))
              (ASM_SIMP_TAC [REAL_LT_DIV; REAL_POW_LT]))
           (REWRITE_TAC [real_div; REAL_MUL_LZERO; GSYM REAL_MUL_LNEG]))
        (MATCH_MP_TAC REAL_LT_MUL))
     (ASM_SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT])) ASM_REAL_ARITH_TAC),5,4,3;
  !(x:real) (p:real) (e:real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)1)
          (p:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
      ==> (?(n:num) (q:num) (r:num).
               (real_le:real->real->bool)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(q:num))
               ((real_pow:real->num->real) (p:real) (n:num)))
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
               ((real_div:real->real->real)
                ((real_of_num:num->real)(r:num))
               ((real_pow:real->num->real) (p:real) (n:num)))))
               (e:real)) [6]
  proof
    let x p e be real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [7];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)1)
           (p:real) [8];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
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
                                                  (then_
                                                     (then_
                                                        (then_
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
                                                                    (thenl_
                                                                    (SUBGOAL_THEN
                                                                    (parse_term
                                                                    "&0 < p /\\ &0 <= p")
                                                                    STRIP_ASSUME_TAC)
                                                                    [ASM_REAL_ARITH_TAC;
                                                                    ALL_TAC])
                                                                    (MP_TAC
                                                                    (ISPECL
                                                                    [
                                                                    parse_term
                                                                    "p:real";
                                                                    parse_term
                                                                    "x:real";
                                                                    parse_term
                                                                    "e:real"]
                                                                    PADIC_RATIONAL_APPROXIMATION_STRADDLE)))
                                                                    (ASM_REWRITE_TAC
                                                                    []))
                                                                    (MATCH_MP_TAC
                                                                    MONO_EXISTS))
                                                                    (X_GEN_TAC
                                                                    (parse_term
                                                                    "n:num")))
                                                                    (ASM_SIMP_TAC
                                                                    [REAL_LT_LDIV_EQ;
                                                                    REAL_LT_RDIV_EQ;
                                                                    REAL_POW_LT;
                                                                    REAL_LE_LDIV_EQ;
                                                                    REAL_LE_RDIV_EQ;
                                                                    LEFT_IMP_EXISTS_THM]))
                                                                    (REWRITE_TAC
                                                                    [LEFT_IMP_EXISTS_THM]))
                                                                    (MAP_EVERY
                                                                    X_GEN_TAC
                                                                    [
                                                                    parse_term
                                                                    "q:real";
                                                                    parse_term
                                                                    "r:real"]))
                                                                    STRIP_TAC)
                                                                    (
                                                                    MP_TAC
                                                                    (ISPEC
                                                                    (parse_term
                                                                    "r:real")
                                                                    integer)))
                                                                 (MP_TAC
                                                                    (
                                                                    ISPEC
                                                                    (parse_term
                                                                    "max q (&0)")
                                                                    integer)))
                                                              (ASM_SIMP_TAC
                                                                 [INTEGER_CLOSED]))
                                                           (REWRITE_TAC
                                                              [IMP_IMP;
                                                              LEFT_AND_EXISTS_THM]))
                                                        (REWRITE_TAC
                                                           [RIGHT_AND_EXISTS_THM]))
                                                     (MATCH_MP_TAC
                                                        MONO_EXISTS))
                                                  (X_GEN_TAC
                                                     (parse_term "a:num")))
                                               (MATCH_MP_TAC MONO_EXISTS))
                                            (X_GEN_TAC (parse_term "b:num")))
                                         (REWRITE_TAC
                                            [REAL_ARITH
                                               (parse_term
                                                  "abs(max q (&0)) = max q (&0)")]))
                                      (SUBGOAL_THEN (parse_term "&0 < r")
                                         ASSUME_TAC))
                                   [then_
                                      (then_
                                         (then_
                                            (then_
                                               (FIRST_X_ASSUM
                                                  ((o) MATCH_MP_TAC
                                                     (MATCH_MP
                                                        (REAL_ARITH
                                                           (parse_term
                                                              "a < r ==> &0 <= a ==> &0 < r")))))
                                               (MATCH_MP_TAC REAL_LE_MUL))
                                            (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                                         (MATCH_MP_TAC REAL_POW_LE))
                                      ASM_REAL_ARITH_TAC;
                                   ASM_SIMP_TAC
                                     [REAL_ARITH
                                        (parse_term "&0 < r ==> abs r = r")]])
                                (DISCH_THEN
                                   (CONJUNCTS_THEN ((o) SUBST1_TAC SYM))))
                             (REWRITE_TAC
                                [REAL_ARITH
                                   (parse_term
                                      "max q (&0) = if &0 <= q then q else &0")]))
                          COND_CASES_TAC) (ASM_SIMP_TAC [REAL_LT_IMP_LE]))
                    (ASM_SIMP_TAC
                       [REAL_LE_MUL; REAL_LT_MUL; REAL_POW_LE; REAL_POW_LT]))
                 (FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (REAL_ARITH
                             (parse_term
                                "abs(q - r) < e ==> &0 < --q /\\ z = &0 /\\ &0 < r\n    ==> abs(z - r) < e"))))))
              (ASM_SIMP_TAC [REAL_LT_DIV; REAL_POW_LT]))
           (REWRITE_TAC [real_div; REAL_MUL_LZERO; GSYM REAL_MUL_LNEG]))
        (MATCH_MP_TAC REAL_LT_MUL))
     (ASM_SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT])) ASM_REAL_ARITH_TAC),9,8,7;
  (!(p:real) (x:real) (e:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> (?(n:num) (q:num) (r:num).
                (real_lt:real->real->bool)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(q:num))
                 ((real_pow:real->num->real) (p:real) (n:num)))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num)))))
                (e:real))) /\
  (!(p:real) (x:real) (e:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)1) (p:real) /\
       (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
       ==> (?(n:num) (q:num) (r:num).
                (real_le:real->real->bool)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(q:num))
                ((real_pow:real->num->real) (p:real) (n:num)))
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(q:num))
                 ((real_pow:real->num->real) (p:real) (n:num)))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)(r:num))
                ((real_pow:real->num->real) (p:real) (n:num)))))
                (e:real))) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!p x e. &0 < e /\\ &1 < p /\\ &0 < x\n            ==> ?n q r. &q / p pow n < x /\\ x < &r / p pow n /\\\n                        abs(&q / p pow n - &r / p pow n) < e) /\\\n   (!p x e. &0 < e /\\ &1 < p /\\ &0 <= x\n           ==> ?n q r. &q / p pow n <= x /\\ x < &r / p pow n /\\\n                       abs(&q / p pow n - &r / p pow n) < e)") (ACCEPT_TAC o CONJUNCT2)),10;
|miz}));;

let RATIONAL_APPROXIMATION = Miz3_inline.prove
 (`!x e. &0 < e ==> ?r. rational r /\ abs(r - x) < e`,
  ("@binding:Library/floor.ml:743:4:RATIONAL_APPROXIMATION:0", {miz|!(x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(r:real).
             (rational:real->bool) (r:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (r:real) (x:real)))
             (e:real)) [1]
proof
  let x e be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)1)
  ((real_of_num:num->real)2) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REAL_ARITH_TAC),2;
  !(q:real) (r:real) (n:num).
      (integer:real->bool) (q:real) /\
      (integer:real->bool) (r:real) /\
      (real_lt:real->real->bool)
      ((real_div:real->real->real) (q:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_div:real->real->real) (r:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (q:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      ((real_div:real->real->real) (r:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
      (e:real)
      ==> (?(r:real).
               (rational:real->bool) (r:real) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (r:real) (x:real)))
               (e:real)) [4]
  proof
    let q r be real;
    let n be num;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_div:real->real->real) (q:real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
    ((real_div:real->real->real) (r:real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
    (e:real)
    ==> (real_lt:real->real->bool) (x:real)
        ((real_div:real->real->real) (r:real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
    ==> (real_lt:real->real->bool)
        ((real_div:real->real->real) (q:real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
        (x:real)
    ==> (integer:real->bool) (r:real)
    ==> (integer:real->bool) (q:real)
    ==> (?(r:real).
             (rational:real->bool) (r:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (r:real) (x:real)))
             (e:real)) [5]
    proof
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) (q:real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)))
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num)))))
             (e:real) [6];
      assume (real_lt:real->real->bool) (x:real)
             ((real_div:real->real->real) (r:real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))) [7];
      assume (real_lt:real->real->bool)
             ((real_div:real->real->real) (q:real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num)))
             (x:real) [8];
      assume (integer:real->bool) (r:real) [9];
      assume (integer:real->bool) (q:real) [10];
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (q:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      (x:real)))
      (e:real) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,10,9,8,7,6;
      (rational:real->bool)
      ((real_div:real->real->real) (q:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (q:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      (x:real)))
      (e:real) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RATIONAL_CLOSED]),2,10,9,8,7,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q / &2 pow n")),2,10,9,8,7,6,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,5;
  !(n:num) (q:real) (r:real).
      (integer:real->bool) (q:real) /\
      (integer:real->bool) (r:real) /\
      (real_lt:real->real->bool)
      ((real_div:real->real->real) (q:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      (x:real) /\
      (real_lt:real->real->bool) (x:real)
      ((real_div:real->real->real) (r:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (q:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
      ((real_div:real->real->real) (r:real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
      (e:real)
      ==> (?(r:real).
               (rational:real->bool) (r:real) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (r:real) (x:real)))
               (e:real)) [13] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "n:num"; parse_term "q:real"; parse_term "r:real"]),2,4;
  (?(n:num) (q:real) (r:real).
       (integer:real->bool) (q:real) /\
       (integer:real->bool) (r:real) /\
       (real_lt:real->real->bool)
       ((real_div:real->real->real) (q:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
       (x:real) /\
       (real_lt:real->real->bool) (x:real)
       ((real_div:real->real->real) (r:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))) /\
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) (q:real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))
       ((real_div:real->real->real) (r:real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
       (e:real))
  ==> (?(r:real).
           (rational:real->bool) (r:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (r:real) (x:real)))
           (e:real)) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,13;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)1)
   ((real_of_num:num->real)2)
   ==> (?(n:num) (q:real) (r:real).
            (integer:real->bool) (q:real) /\
            (integer:real->bool) (r:real) /\
            (real_lt:real->real->bool)
            ((real_div:real->real->real) (q:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)))
            (x:real) /\
            (real_lt:real->real->bool) (x:real)
            ((real_div:real->real->real) (r:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_div:real->real->real) (q:real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num)))
            ((real_div:real->real->real) (r:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)))))
            (e:real)))
  ==> (?(r:real).
           (rational:real->bool) (r:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (r:real) (x:real)))
           (e:real)) [15] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,3,14;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "&2:real"; parse_term "x:real"; parse_term "e:real"]
     PADIC_RATIONAL_APPROXIMATION_STRADDLE)),2,15;
|miz}));;

let RATIONAL_BETWEEN = Miz3_inline.prove
 (`!a b. a < b ==> ?q. rational q /\ a < q /\ q < b`,
  ("@binding:Library/floor.ml:753:4:RATIONAL_BETWEEN:0", {miz|!(a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real)
    ==> (?(q:real).
             (rational:real->bool) (q:real) /\
             (real_lt:real->real->bool) (a:real) (q:real) /\
             (real_lt:real->real->bool) (q:real) (b:real)) [1]
proof
  let a b be real;
  assume (real_lt:real->real->bool) (a:real) (b:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real)
   ((real_sub:real->real->real) (b:real) (a:real))
  ((real_of_num:num->real)4)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REAL_ARITH_TAC),2;
  !(r:real).
      (rational:real->bool) (r:real) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (r:real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (a:real) (b:real))
      ((real_of_num:num->real)2))))
      ((real_div:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)4))
      ==> (real_lt:real->real->bool) (a:real) (r:real) /\
          (real_lt:real->real->bool) (r:real) (b:real) [4]
    by MIZ3_HOL_CONTEXT [""] (ASM_REAL_ARITH_TAC),2;
  !(r:real).
      (rational:real->bool) (r:real) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (r:real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) (a:real) (b:real))
      ((real_of_num:num->real)2))))
      ((real_div:real->real->real)
       ((real_sub:real->real->real) (b:real) (a:real))
      ((real_of_num:num->real)4))
      ==> (rational:real->bool) (r:real) /\
          (real_lt:real->real->bool) (a:real) (r:real) /\
          (real_lt:real->real->bool) (r:real) (b:real) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC []),2,4;
  (?(r:real).
       (rational:real->bool) (r:real) /\
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (r:real)
       ((real_div:real->real->real)
        ((real_add:real->real->real) (a:real) (b:real))
       ((real_of_num:num->real)2))))
       ((real_div:real->real->real)
        ((real_sub:real->real->real) (b:real) (a:real))
       ((real_of_num:num->real)4)))
  ==> (?(q:real).
           (rational:real->bool) (q:real) /\
           (real_lt:real->real->bool) (a:real) (q:real) /\
           (real_lt:real->real->bool) (q:real) (b:real)) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real)
    ((real_sub:real->real->real) (b:real) (a:real))
   ((real_of_num:num->real)4))
   ==> (?(r:real).
            (rational:real->bool) (r:real) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (r:real)
            ((real_div:real->real->real)
             ((real_add:real->real->real) (a:real) (b:real))
            ((real_of_num:num->real)2))))
            ((real_div:real->real->real)
             ((real_sub:real->real->real) (b:real) (a:real))
            ((real_of_num:num->real)4))))
  ==> (?(q:real).
           (rational:real->bool) (q:real) /\
           (real_lt:real->real->bool) (a:real) (q:real) /\
           (real_lt:real->real->bool) (q:real) (b:real)) [7]
    by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,3,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "(a + b) / &2"; parse_term "(b - a) / &4"]
     RATIONAL_APPROXIMATION)),2,7;
|miz}));;

let RATIONAL_BETWEEN_EQ = Miz3_inline.prove
 (`!a b. (?q. rational q /\ a < q /\ q < b) <=> a < b`,
  ("@binding:Library/floor.ml:760:4:RATIONAL_BETWEEN_EQ:0", {miz|!(a:real) (b:real).
    (?(q:real).
         (rational:real->bool) (q:real) /\
         (real_lt:real->real->bool) (a:real) (q:real) /\
         (real_lt:real->real->bool) (q:real) (b:real)) =
    (real_lt:real->real->bool) (a:real) (b:real) [1] by MESON_TAC [RATIONAL_BETWEEN; REAL_LT_TRANS];
|miz}));;

let RATIONAL_APPROXIMATION_STRADDLE = Miz3_inline.prove
 (`!x e. &0 < e
         ==> ?a b. rational a /\ rational b /\
                   a < x /\ x < b /\ abs(b - a) < e`,
  ("@binding:Library/floor.ml:764:4:RATIONAL_APPROXIMATION_STRADDLE:0", {miz|!(x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(a:real) (b:real).
             (rational:real->bool) (a:real) /\
             (rational:real->bool) (b:real) /\
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (a:real)))
             (e:real)) [1]
proof
  let x e be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REAL_ARITH_TAC),2;
  !(r:real).
      (rational:real->bool) (r:real) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (r:real)
      ((real_sub:real->real->real) (x:real)
      ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4)))))
      ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4))
      ==> (?(b:real).
               (rational:real->bool) (r:real) /\
               (rational:real->bool) (b:real) /\
               (real_lt:real->real->bool) (r:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (b:real) (r:real)))
               (e:real)) [4]
  proof
    let r be real;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (r:real)
    ((real_sub:real->real->real) (x:real)
    ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4)))))
    ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4))
    ==> (rational:real->bool) (r:real)
    ==> (?(b:real).
             (rational:real->bool) (r:real) /\
             (rational:real->bool) (b:real) /\
             (real_lt:real->real->bool) (r:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (r:real)))
             (e:real)) [5]
    proof
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (r:real)
             ((real_sub:real->real->real) (x:real)
             ((real_div:real->real->real) (e:real)
             ((real_of_num:num->real)4)))))
             ((real_div:real->real->real) (e:real)
             ((real_of_num:num->real)4)) [6];
      assume (rational:real->bool) (r:real) [7];
      !(r':real).
          (rational:real->bool) (r':real) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (r':real)
          ((real_add:real->real->real) (x:real)
          ((real_div:real->real->real) (e:real)
          ((real_of_num:num->real)4)))))
          ((real_div:real->real->real) (e:real)
          ((real_of_num:num->real)4))
          ==> (rational:real->bool) (r:real) /\
              (rational:real->bool) (r':real) /\
              (real_lt:real->real->bool) (r:real) (x:real) /\
              (real_lt:real->real->bool) (x:real) (r':real) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (r':real) (r:real)))
              (e:real) [8]
      proof
        let r' be real;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (r':real)
        ((real_add:real->real->real) (x:real)
        ((real_div:real->real->real) (e:real)
        ((real_of_num:num->real)4)))))
        ((real_div:real->real->real) (e:real)
        ((real_of_num:num->real)4))
        ==> (rational:real->bool) (r':real)
        ==> (rational:real->bool) (r:real) /\
            (rational:real->bool) (r':real) /\
            (real_lt:real->real->bool) (r:real) (x:real) /\
            (real_lt:real->real->bool) (x:real) (r':real) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (r':real) (r:real)))
            (e:real) [9]
        proof
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (r':real)
                 ((real_add:real->real->real) (x:real)
                 ((real_div:real->real->real) (e:real)
                 ((real_of_num:num->real)4)))))
                 ((real_div:real->real->real) (e:real)
                 ((real_of_num:num->real)4)) [10];
          assume (rational:real->bool) (r':real) [11];
          (real_lt:real->real->bool) (r:real) (x:real) /\
          (real_lt:real->real->bool) (x:real) (r':real) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (r':real) (r:real)))
          (e:real) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,7,6,11,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,7,6,11,10,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),2,7,6,9;
      (?(r:real).
           (rational:real->bool) (r:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (r:real)
           ((real_add:real->real->real) (x:real)
           ((real_div:real->real->real) (e:real)
           ((real_of_num:num->real)4)))))
           ((real_div:real->real->real) (e:real)
           ((real_of_num:num->real)4)))
      ==> (?(b:real).
               (rational:real->bool) (r:real) /\
               (rational:real->bool) (b:real) /\
               (real_lt:real->real->bool) (r:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (b:real) (r:real)))
               (e:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,7,6,8;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_div:real->real->real) (e:real)
       ((real_of_num:num->real)4))
       ==> (?(r:real).
                (rational:real->bool) (r:real) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (r:real)
                ((real_add:real->real->real) (x:real)
                ((real_div:real->real->real) (e:real)
                ((real_of_num:num->real)4)))))
                ((real_div:real->real->real) (e:real)
                ((real_of_num:num->real)4))))
      ==> (?(b:real).
               (rational:real->bool) (r:real) /\
               (rational:real->bool) (b:real) /\
               (real_lt:real->real->bool) (r:real) (x:real) /\
               (real_lt:real->real->bool) (x:real) (b:real) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (b:real) (r:real)))
               (e:real)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),2,7,6,3,13;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "x + e / &4"; parse_term "e / &4"]
     RATIONAL_APPROXIMATION)),2,7,6,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,5;
  (?(r:real).
       (rational:real->bool) (r:real) /\
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (r:real)
       ((real_sub:real->real->real) (x:real)
       ((real_div:real->real->real) (e:real)
       ((real_of_num:num->real)4)))))
       ((real_div:real->real->real) (e:real)
       ((real_of_num:num->real)4)))
  ==> (?(a:real) (b:real).
           (rational:real->bool) (a:real) /\
           (rational:real->bool) (b:real) /\
           (real_lt:real->real->bool) (a:real) (x:real) /\
           (real_lt:real->real->bool) (x:real) (b:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real)) [15]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,4;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_div:real->real->real) (e:real) ((real_of_num:num->real)4))
   ==> (?(r:real).
            (rational:real->bool) (r:real) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (r:real)
            ((real_sub:real->real->real) (x:real)
            ((real_div:real->real->real) (e:real)
            ((real_of_num:num->real)4)))))
            ((real_div:real->real->real) (e:real)
            ((real_of_num:num->real)4))))
  ==> (?(a:real) (b:real).
           (rational:real->bool) (a:real) /\
           (rational:real->bool) (b:real) /\
           (real_lt:real->real->bool) (a:real) (x:real) /\
           (real_lt:real->real->bool) (x:real) (b:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real)) [16] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),2,3,15;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "x - e / &4"; parse_term "e / &4"]
     RATIONAL_APPROXIMATION)),2,16;
|miz}));;

let RATIONAL_APPROXIMATION_ABOVE = Miz3_inline.prove
 (`!x e. &0 < e ==> ?q. rational q /\ x < q /\ q < x + e`,
  ("@binding:Library/floor.ml:779:4:RATIONAL_APPROXIMATION_ABOVE:0", {miz|!(x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(q:real).
             (rational:real->bool) (q:real) /\
             (real_lt:real->real->bool) (x:real) (q:real) /\
             (real_lt:real->real->bool) (q:real)
             ((real_add:real->real->real) (x:real) (e:real))) [1]
proof
  let x e be real;
  assume (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [2];
  !(a:real) (b:real).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real) (a:real)))
      (e:real)
      ==> (real_lt:real->real->bool) (x:real) (b:real)
      ==> (real_lt:real->real->bool) (a:real) (x:real)
      ==> (rational:real->bool) (b:real)
      ==> (rational:real->bool) (a:real)
      ==> (rational:real->bool) (b:real) [3]
  proof
    let a b be real;
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real) [4];
    assume (real_lt:real->real->bool) (x:real) (b:real) [5];
    assume (real_lt:real->real->bool) (a:real) (x:real) [6];
    assume (rational:real->bool) (b:real) [7];
    assume (rational:real->bool) (a:real) [8];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,8,7,6,5,4;
  !(a:real) (b:real).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real) (a:real)))
      (e:real)
      ==> (real_lt:real->real->bool) (x:real) (b:real)
      ==> (real_lt:real->real->bool) (a:real) (x:real)
      ==> (rational:real->bool) (b:real)
      ==> (rational:real->bool) (a:real)
      ==> (real_lt:real->real->bool) (x:real) (b:real) [9]
  proof
    let a b be real;
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real) [10];
    assume (real_lt:real->real->bool) (x:real) (b:real) [11];
    assume (real_lt:real->real->bool) (a:real) (x:real) [12];
    assume (rational:real->bool) (b:real) [13];
    assume (rational:real->bool) (a:real) [14];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,14,13,12,11,10;
  !(a:real) (b:real).
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real) (a:real)))
      (e:real)
      ==> (real_lt:real->real->bool) (x:real) (b:real)
      ==> (real_lt:real->real->bool) (a:real) (x:real)
      ==> (rational:real->bool) (b:real)
      ==> (rational:real->bool) (a:real)
      ==> (real_lt:real->real->bool) (b:real)
          ((real_add:real->real->real) (x:real) (e:real)) [15]
  proof
    let a b be real;
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real) [16];
    assume (real_lt:real->real->bool) (x:real) (b:real) [17];
    assume (real_lt:real->real->bool) (a:real) (x:real) [18];
    assume (rational:real->bool) (b:real) [19];
    assume (rational:real->bool) (a:real) [20];
    (real_lt:real->real->bool) (b:real)
    ((real_add:real->real->real) (x:real) (e:real)) [21]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,20,19,18,17,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,20,19,18,17,16,21;
  !(b:real).
      (?(a:real).
           (rational:real->bool) (a:real) /\
           (rational:real->bool) (b:real) /\
           (real_lt:real->real->bool) (a:real) (x:real) /\
           (real_lt:real->real->bool) (x:real) (b:real) /\
           (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real) (a:real)))
           (e:real))
      ==> (rational:real->bool) (b:real) /\
          (real_lt:real->real->bool) (x:real) (b:real) /\
          (real_lt:real->real->bool) (b:real)
          ((real_add:real->real->real) (x:real) (e:real)) [22]
    by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),2,3,9,15;
  (?(b:real) (a:real).
       (rational:real->bool) (a:real) /\
       (rational:real->bool) (b:real) /\
       (real_lt:real->real->bool) (a:real) (x:real) /\
       (real_lt:real->real->bool) (x:real) (b:real) /\
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (b:real) (a:real)))
       (e:real))
  ==> (?(q:real).
           (rational:real->bool) (q:real) /\
           (real_lt:real->real->bool) (x:real) (q:real) /\
           (real_lt:real->real->bool) (q:real)
           ((real_add:real->real->real) (x:real) (e:real))) [23]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),2,22;
  (?(a:real) (b:real).
       (rational:real->bool) (a:real) /\
       (rational:real->bool) (b:real) /\
       (real_lt:real->real->bool) (a:real) (x:real) /\
       (real_lt:real->real->bool) (x:real) (b:real) /\
       (real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (b:real) (a:real)))
       (e:real))
  ==> (?(q:real).
           (rational:real->bool) (q:real) /\
           (real_lt:real->real->bool) (x:real) (q:real) /\
           (real_lt:real->real->bool) (q:real)
           ((real_add:real->real->real) (x:real) (e:real))) [24]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),2,23;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
   ==> (?(a:real) (b:real).
            (rational:real->bool) (a:real) /\
            (rational:real->bool) (b:real) /\
            (real_lt:real->real->bool) (a:real) (x:real) /\
            (real_lt:real->real->bool) (x:real) (b:real) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (b:real) (a:real)))
            (e:real)))
  ==> (?(q:real).
           (rational:real->bool) (q:real) /\
           (real_lt:real->real->bool) (x:real) (q:real) /\
           (real_lt:real->real->bool) (q:real)
           ((real_add:real->real->real) (x:real) (e:real))) [25]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),2,24;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "x:real"; parse_term "e:real"]
     RATIONAL_APPROXIMATION_STRADDLE)),2,25;
|miz}));;

let RATIONAL_APPROXIMATION_BELOW = Miz3_inline.prove
 (`!x e. &0 < e ==> ?q. rational q /\ x - e < q /\ q < x`,
  ("@binding:Library/floor.ml:787:4:RATIONAL_APPROXIMATION_BELOW:0", {miz|!(x:real) (e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(q:real).
             (rational:real->bool) (q:real) /\
             (real_lt:real->real->bool)
             ((real_sub:real->real->real) (x:real) (e:real))
             (q:real) /\
             (real_lt:real->real->bool) (q:real) (x:real)) [1]
proof
  !(e:real) (x:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (?(q:real).
               (rational:real->bool) (q:real) /\
               (real_lt:real->real->bool)
               ((real_sub:real->real->real) (x:real) (e:real))
               (q:real) /\
               (real_lt:real->real->bool) (q:real) (x:real)) [2]
  proof
    let e x be real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [3];
    !(b:real) (a:real).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (b:real) (a:real)))
        (e:real)
        ==> (real_lt:real->real->bool) (x:real) (b:real)
        ==> (real_lt:real->real->bool) (a:real) (x:real)
        ==> (rational:real->bool) (b:real)
        ==> (rational:real->bool) (a:real)
        ==> (rational:real->bool) (a:real) [4]
    proof
      let b a be real;
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (a:real)))
             (e:real) [5];
      assume (real_lt:real->real->bool) (x:real) (b:real) [6];
      assume (real_lt:real->real->bool) (a:real) (x:real) [7];
      assume (rational:real->bool) (b:real) [8];
      assume (rational:real->bool) (a:real) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,9,8,7,6,5;
    !(b:real) (a:real).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (b:real) (a:real)))
        (e:real)
        ==> (real_lt:real->real->bool) (x:real) (b:real)
        ==> (real_lt:real->real->bool) (a:real) (x:real)
        ==> (rational:real->bool) (b:real)
        ==> (rational:real->bool) (a:real)
        ==> (real_lt:real->real->bool)
            ((real_sub:real->real->real) (x:real) (e:real))
            (a:real) [10]
    proof
      let b a be real;
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (a:real)))
             (e:real) [11];
      assume (real_lt:real->real->bool) (x:real) (b:real) [12];
      assume (real_lt:real->real->bool) (a:real) (x:real) [13];
      assume (rational:real->bool) (b:real) [14];
      assume (rational:real->bool) (a:real) [15];
      (real_lt:real->real->bool)
      ((real_sub:real->real->real) (x:real) (e:real))
      (a:real) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,15,14,13,12,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,15,14,13,12,11,16;
    !(b:real) (a:real).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (b:real) (a:real)))
        (e:real)
        ==> (real_lt:real->real->bool) (x:real) (b:real)
        ==> (real_lt:real->real->bool) (a:real) (x:real)
        ==> (rational:real->bool) (b:real)
        ==> (rational:real->bool) (a:real)
        ==> (real_lt:real->real->bool) (a:real) (x:real) [17]
    proof
      let b a be real;
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (a:real)))
             (e:real) [18];
      assume (real_lt:real->real->bool) (x:real) (b:real) [19];
      assume (real_lt:real->real->bool) (a:real) (x:real) [20];
      assume (rational:real->bool) (b:real) [21];
      assume (rational:real->bool) (a:real) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,22,21,20,19,18;
    !(a:real).
        (?(b:real).
             (rational:real->bool) (a:real) /\
             (rational:real->bool) (b:real) /\
             (real_lt:real->real->bool) (a:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (b:real) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (b:real) (a:real)))
             (e:real))
        ==> (rational:real->bool) (a:real) /\
            (real_lt:real->real->bool)
            ((real_sub:real->real->real) (x:real) (e:real))
            (a:real) /\
            (real_lt:real->real->bool) (a:real) (x:real) [23]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),3,4,10,17;
    (?(a:real) (b:real).
         (rational:real->bool) (a:real) /\
         (rational:real->bool) (b:real) /\
         (real_lt:real->real->bool) (a:real) (x:real) /\
         (real_lt:real->real->bool) (x:real) (b:real) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (b:real) (a:real)))
         (e:real))
    ==> (?(q:real).
             (rational:real->bool) (q:real) /\
             (real_lt:real->real->bool)
             ((real_sub:real->real->real) (x:real) (e:real))
             (q:real) /\
             (real_lt:real->real->bool) (q:real) (x:real)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,23;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
     ==> (?(a:real) (b:real).
              (rational:real->bool) (a:real) /\
              (rational:real->bool) (b:real) /\
              (real_lt:real->real->bool) (a:real) (x:real) /\
              (real_lt:real->real->bool) (x:real) (b:real) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real) (a:real)))
              (e:real)))
    ==> (?(q:real).
             (rational:real->bool) (q:real) /\
             (real_lt:real->real->bool)
             ((real_sub:real->real->real) (x:real) (e:real))
             (q:real) /\
             (real_lt:real->real->bool) (q:real) (x:real)) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "x:real"; parse_term "e:real"]
     RATIONAL_APPROXIMATION_STRADDLE)),3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let INFINITE_RATIONAL_IN_RANGE = Miz3_inline.prove
 (`!a b. a < b ==> INFINITE {q | rational q /\ a < q /\ q < b}`,
  ("@binding:Library/floor.ml:794:4:INFINITE_RATIONAL_IN_RANGE:0", {miz|!(a:real) (b:real).
    (real_lt:real->real->bool) (a:real) (b:real)
    ==> (INFINITE:(real->bool)->bool)
        {(q:real) | (rational:real->bool) (q:real) /\
                    (real_lt:real->real->bool) (a:real) (q:real) /\
                    (real_lt:real->real->bool) (q:real) (b:real)} [1]
proof
  let a b be real;
  assume (real_lt:real->real->bool) (a:real) (b:real) [2];
  ?(a':real).
      (rational:real->bool) (a':real) /\
      (real_lt:real->real->bool) (a:real) (a':real) /\
      (real_lt:real->real->bool) (a':real) (b:real) [3]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC RATIONAL_BETWEEN),2,2;
  !(x:real).
      (real_lt:real->real->bool) (x:real) (b:real)
      ==> (real_lt:real->real->bool) (a:real) (x:real)
      ==> (rational:real->bool) (x:real)
      ==> (?(y:real).
               (rational:real->bool) (y:real) /\
               (real_lt:real->real->bool) (a:real) (y:real) /\
               (real_lt:real->real->bool) (y:real)
               ((real_min:real->real->real) (b:real) (x:real))) [4]
  proof
    let x be real;
    assume (real_lt:real->real->bool) (x:real) (b:real) [5];
    assume (real_lt:real->real->bool) (a:real) (x:real) [6];
    assume (rational:real->bool) (x:real) [7];
    (real_lt:real->real->bool) (a:real)
    ((real_min:real->real->real) (b:real) (x:real)) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_MIN]),2,7,6,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC RATIONAL_BETWEEN),2,7,6,5,8;
  (?(a':real).
       (rational:real->bool) (a':real) /\
       (real_lt:real->real->bool) (a:real) (a':real) /\
       (real_lt:real->real->bool) (a':real) (b:real)) /\
  (!(x:real).
       (rational:real->bool) (x:real) /\
       (real_lt:real->real->bool) (a:real) (x:real) /\
       (real_lt:real->real->bool) (x:real) (b:real)
       ==> (?(y:real).
                (rational:real->bool) (y:real) /\
                (real_lt:real->real->bool) (a:real) (y:real) /\
                (real_lt:real->real->bool) (y:real)
                ((real_min:real->real->real) (b:real) (x:real)))) [9]
    by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),2,3,4;
  (?(a':real).
       (rational:real->bool) (a':real) /\
       (real_lt:real->real->bool) (a:real) (a':real) /\
       (real_lt:real->real->bool) (a':real) (b:real)) /\
  (!(n:num) (x:real).
       (rational:real->bool) (x:real) /\
       (real_lt:real->real->bool) (a:real) (x:real) /\
       (real_lt:real->real->bool) (x:real) (b:real)
       ==> (?(y:real).
                ((rational:real->bool) (y:real) /\
                 (real_lt:real->real->bool) (a:real) (y:real) /\
                 (real_lt:real->real->bool) (y:real) (b:real)) /\
                (real_lt:real->real->bool) (y:real) (x:real))) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; GSYM REAL_LT_MIN]),2,9;
  ?(q:num->real).
      (!(n:num).
           (rational:real->bool) ((q:num->real) (n:num)) /\
           (real_lt:real->real->bool) (a:real) ((q:num->real) (n:num)) /\
           (real_lt:real->real->bool) ((q:num->real) (n:num)) (b:real)) /\
      (!(n:num).
           (real_lt:real->real->bool)
           ((q:num->real) ((SUC:num->num) (n:num)))
           ((q:num->real) (n:num))) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC DEPENDENT_CHOICE),2,10;
  !(q:num->real).
      (!(n:num).
           (real_lt:real->real->bool)
           ((q:num->real) ((SUC:num->num) (n:num)))
           ((q:num->real) (n:num)))
      ==> (!(n:num).
               (rational:real->bool) ((q:num->real) (n:num)) /\
               (real_lt:real->real->bool) (a:real)
               ((q:num->real) (n:num)) /\
               (real_lt:real->real->bool) ((q:num->real) (n:num))
               (b:real))
      ==> (INFINITE:(real->bool)->bool)
          {(q:real) | (rational:real->bool) (q:real) /\
                      (real_lt:real->real->bool) (a:real) (q:real) /\
                      (real_lt:real->real->bool) (q:real) (b:real)} [12]
  proof
    let q be num->real;
    assume !(n:num).
               (real_lt:real->real->bool)
               ((q:num->real) ((SUC:num->num) (n:num)))
               ((q:num->real) (n:num)) [13];
    assume !(n:num).
               (rational:real->bool) ((q:num->real) (n:num)) /\
               (real_lt:real->real->bool) (a:real)
               ((q:num->real) (n:num)) /\
               (real_lt:real->real->bool) ((q:num->real) (n:num))
               (b:real) [14];
    (!(x:num) (y:num) (z:num).
         (real_lt:real->real->bool) ((q:num->real) (y:num))
         ((q:num->real) (x:num)) /\
         (real_lt:real->real->bool) ((q:num->real) (z:num))
         ((q:num->real) (y:num))
         ==> (real_lt:real->real->bool) ((q:num->real) (z:num))
             ((q:num->real) (x:num))) /\
    (!(n:num).
         (real_lt:real->real->bool)
         ((q:num->real) ((SUC:num->num) (n:num)))
         ((q:num->real) (n:num))) [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_LT_TRANS]),2,14,13;
    !(m:num) (n:num).
        (m:num) < (n:num)
        ==> (real_lt:real->real->bool) ((q:num->real) (n:num))
            ((q:num->real) (m:num)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),2,14,13,15;
    !(x:num) (y:num).
        (q:num->real) (x:num) = (q:num->real) (y:num)
        ==> (x:num) = (y:num) [17] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!m n. m < n ==> (q:num->real) n < q m")
  (fun th -> MESON_TAC [LT_CASES; th; REAL_LT_REFL])),2,14,13,16;
    (INFINITE:(num->bool)->bool) (:num) /\
    (!(x:num) (y:num).
         (x:num) IN (:num) /\
         (y:num) IN (:num) /\
         (q:num->real) (x:num) = (q:num->real) (y:num)
         ==> (x:num) = (y:num)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_INFINITE; IN_UNIV]),2,14,13,17;
    (INFINITE:(real->bool)->bool)
    ((IMAGE:(num->real)->(num->bool)->real->bool) (q:num->real) (:num)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE),2,14,13,18;
    (IMAGE:(num->real)->(num->bool)->real->bool) (q:num->real) (:num) SUBSET
    {(q:real) | (rational:real->bool) (q:real) /\
                (real_lt:real->real->bool) (a:real) (q:real) /\
                (real_lt:real->real->bool) (q:real) (b:real)} [20]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),2,14,13;
    (INFINITE:(real->bool)->bool)
    ((IMAGE:(num->real)->(num->bool)->real->bool) (q:num->real) (:num)) /\
    (IMAGE:(num->real)->(num->bool)->real->bool) (q:num->real) (:num) SUBSET
    {(q:real) | (rational:real->bool) (q:real) /\
                (real_lt:real->real->bool) (a:real) (q:real) /\
                (real_lt:real->real->bool) (q:real) (b:real)} [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,14,13,19,20;
    ?(s:real->bool).
        (INFINITE:(real->bool)->bool) (s:real->bool) /\
        (s:real->bool) SUBSET
        {(q:real) | (rational:real->bool) (q:real) /\
                    (real_lt:real->real->bool) (a:real) (q:real) /\
                    (real_lt:real->real->bool) (q:real) (b:real)} [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "IMAGE (q:num->real) (:num)")),2,14,13,21;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INFINITE_SUPERSET),2,14,13,22;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "?q. (!n. rational(q n) /\\ a < q n /\\ q n < b) /\\ (!n. q(SUC n) < q n)")
  STRIP_ASSUME_TAC),2,11,12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Converting a congruence over N or Z into a real equivalent.               *)
(* ------------------------------------------------------------------------- *)

let REAL_CONGRUENCE = Miz3_inline.prove
 (`!a b n. (a == b) (mod n) <=>
           if n = 0 then &a:real = &b
           else integer((&a - &b) / &n)`,
  ("@binding:Library/floor.ml:817:4:REAL_CONGRUENCE:0", {miz|!(a:num) (b:num) (n:num).
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (if (n:num) = 0
     then (real_of_num:num->real)(a:num) =
          (real_of_num:num->real)(b:num)
     else (integer:real->bool)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)(b:num)))
          ((real_of_num:num->real)(n:num)))) [1]
proof
  let a b n be num;
  (n:num) = 0
  ==> ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
      (real_of_num:num->real)(a:num) =
      (real_of_num:num->real)(b:num) [2]
  proof
    assume (n:num) = 0 [3];
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) 0) =
    (a:num) =
    (b:num) [4] by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ]),3,4;
  ~((n:num) = 0)
  ==> ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
      (integer:real->bool)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
       ((real_of_num:num->real)(b:num)))
      ((real_of_num:num->real)(n:num))) [5]
  proof
    assume ~((n:num) = 0) [6];
    (?(d:int).
         (int_sub:int->int->int) ((int_of_num:num->int)(a:num))
         ((int_of_num:num->int)(b:num)) =
         (int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (d:int)) =
    (?(x:int).
         (int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (x:int) =
         (int_sub:int->int->int) ((int_of_num:num->int)(a:num))
         ((int_of_num:num->int)(b:num))) [7]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (?(x:int).
         (int_mul:int->int->int) ((int_of_num:num->int)(n:num)) (x:int) =
         (int_sub:int->int->int) ((int_of_num:num->int)(a:num))
         ((int_of_num:num->int)(b:num))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [num_congruent; int_congruent]),6,7;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (?(x:int).
         (real_mul:real->real->real)
         ((real_of_int:int->real) ((int_of_num:num->int)(n:num)))
         ((real_of_int:int->real) (x:int)) =
         (real_sub:real->real->real)
         ((real_of_int:int->real) ((int_of_num:num->int)(a:num)))
         ((real_of_int:int->real) ((int_of_num:num->int)(b:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM int_sub_th; GSYM int_mul_th; GSYM int_eq]),6,8;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (?(x:int).
         (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_int:int->real) (x:int)) =
         (real_sub:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_of_num:num->real)(b:num))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM int_of_num_th]),6,9;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (?(x:int).
         (real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_of_num:num->real)(b:num)))
         ((real_of_num:num->real)(n:num)) =
         (real_of_int:int->real) (x:int)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD (parse_term "~(n:real = &0) ==> (x / n = y <=> n * y = x)")]),6,10;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
     ((real_of_num:num->real)(b:num)))
     ((real_of_num:num->real)(n:num)) IN
     (IMAGE:(int->real)->(int->bool)->real->bool)
     (real_of_int:int->real)
     (:int)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_IMAGE; IN_UNIV]),6,11;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (IMAGE:(int->real)->(int->bool)->real->bool)
    (real_of_int:int->real)
    (:int)
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
     ((real_of_num:num->real)(b:num)))
    ((real_of_num:num->real)(n:num))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM IN]),6,12;
    ((a:num) == (b:num)) ((num_mod:num->num->num->bool) (n:num)) =
    (integer:real->bool)
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
     ((real_of_num:num->real)(b:num)))
    ((real_of_num:num->real)(n:num))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM IMAGE_REAL_OF_INT_UNIV]),6,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ]),6,14;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
|miz}));;

let REAL_INT_CONGRUENCE = Miz3_inline.prove
 (`!a b n. (a == b) (mod n) <=>
           if n = &0 then real_of_int a = real_of_int b
           else integer((real_of_int a - real_of_int b) / real_of_int n)`,
  ("@binding:Library/floor.ml:832:4:REAL_INT_CONGRUENCE:0", {miz|!(a:int) (b:int) (n:int).
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (if (n:int) = (int_of_num:num->int)0
     then (real_of_int:int->real) (a:int) =
          (real_of_int:int->real) (b:int)
     else (integer:real->bool)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_int:int->real) (a:int))
           ((real_of_int:int->real) (b:int)))
          ((real_of_int:int->real) (n:int)))) [1]
proof
  let a b n be int;
  (n:int) = (int_of_num:num->int)0
  ==> ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
      (real_of_int:int->real) (a:int) =
      (real_of_int:int->real) (b:int) [2]
  proof
    assume (n:int) = (int_of_num:num->int)0 [3];
    ((a:int) == (b:int))
    ((int_mod:int->int->int->bool) ((int_of_num:num->int)0)) =
    (a:int) =
    (b:int) [4] by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM int_eq]),3,4;
  ~((n:int) = (int_of_num:num->int)0)
  ==> ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
      (integer:real->bool)
      ((real_div:real->real->real)
       ((real_sub:real->real->real) ((real_of_int:int->real) (a:int))
       ((real_of_int:int->real) (b:int)))
      ((real_of_int:int->real) (n:int))) [5]
  proof
    assume ~((n:int) = (int_of_num:num->int)0) [6];
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (?(x:int).
         (int_mul:int->int->int) (n:int) (x:int) =
         (int_sub:int->int->int) (a:int) (b:int)) [7]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC INTEGER_RULE),6;
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (?(x:int).
         (real_mul:real->real->real) ((real_of_int:int->real) (n:int))
         ((real_of_int:int->real) (x:int)) =
         (real_sub:real->real->real) ((real_of_int:int->real) (a:int))
         ((real_of_int:int->real) (b:int))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM int_mul_th; GSYM int_sub_th; GSYM int_eq]),6,7;
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (?(x:int).
         (real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_int:int->real) (a:int))
         ((real_of_int:int->real) (b:int)))
         ((real_of_int:int->real) (n:int)) =
         (real_of_int:int->real) (x:int)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [GSYM int_of_num_th;
  GSYM int_eq;
  REAL_FIELD (parse_term "~(n:real = &0) ==> (x / n = y <=> n * y = x)")]),6,8;
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_int:int->real) (a:int))
     ((real_of_int:int->real) (b:int)))
     ((real_of_int:int->real) (n:int)) IN
     (IMAGE:(int->real)->(int->bool)->real->bool)
     (real_of_int:int->real)
     (:int)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_IMAGE; IN_UNIV]),6,9;
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (IMAGE:(int->real)->(int->bool)->real->bool)
    (real_of_int:int->real)
    (:int)
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_int:int->real) (a:int))
     ((real_of_int:int->real) (b:int)))
    ((real_of_int:int->real) (n:int))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM IN]),6,10;
    ((a:int) == (b:int)) ((int_mod:int->int->int->bool) (n:int)) =
    (integer:real->bool)
    ((real_div:real->real->real)
     ((real_sub:real->real->real) ((real_of_int:int->real) (a:int))
     ((real_of_int:int->real) (b:int)))
    ((real_of_int:int->real) (n:int))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM IMAGE_REAL_OF_INT_UNIV]),6,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM int_eq]),6,12;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A simple tactic to try and prove that a real expression is integral.      *)
(* ------------------------------------------------------------------------- *)

let (REAL_INTEGER_TAC:tactic) =
  let base = MATCH_ACCEPT_TAC(CONJUNCT1 INTEGER_CLOSED) ORELSE
             MATCH_ACCEPT_TAC INTEGER_REAL_OF_INT
  and step =
    MAP_FIRST MATCH_MP_TAC (CONJUNCTS(CONJUNCT2 INTEGER_CLOSED)) THEN
    TRY CONJ_TAC in
  let tac = REPEAT step THEN base in
  fun (asl,w) ->
   (match w with
     Comb(Const("integer",_),t) ->
      (tac ORELSE
       (CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN tac)) (asl,w)
    | _ -> failwith "REAL_INTEGER_TAC: Goal not of expected form");;

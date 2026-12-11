(* ========================================================================= *)
(* Feuerbach's theorem.                                                      *)
(* ========================================================================= *)

needs "Multivariate/convex.ml";;

(* ------------------------------------------------------------------------- *)
(* Algebraic condition for two circles to be tangent to each other.          *)
(* ------------------------------------------------------------------------- *)

let CIRCLES_TANGENT = Miz3_inline.prove
 (`!r1 r2 c1 c2.
        &0 <= r1 /\ &0 <= r2 /\
        (dist(c1,c2) = r1 + r2 \/ dist(c1,c2) = abs(r1 - r2))
        ==> c1 = c2 /\ r1 = r2 \/
            ?!x:real^2. dist(c1,x) = r1 /\ dist(c2,x) = r2`,
  ("@binding:100/feuerbach.ml:11:4:CIRCLES_TANGENT:0", {miz|!(r1:real) (r2:real) (c1:real^2) (c2:real^2).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r1:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r2:real) /\
    ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
     (real_add:real->real->real) (r1:real) (r2:real) \/
     (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
     (real_abs:real->real)
     ((real_sub:real->real->real) (r1:real) (r2:real)))
    ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
        (?!(x:real^2).
             (distance:real^2#real^2->real) ((c1:real^2),(x:real^2)) =
             (r1:real) /\
             (distance:real^2#real^2->real) ((c2:real^2),(x:real^2)) =
             (r2:real)) [1]
proof
  !(r2:real) (r1:real).
      (!(c1:real^2) (c2:real^2).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r1:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r2:real) /\
           ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_add:real->real->real) (r1:real) (r2:real) \/
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_abs:real->real)
            ((real_sub:real->real->real) (r1:real) (r2:real)))
           ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
               (?!(x:real^2).
                    (distance:real^2#real^2->real)
                    ((c1:real^2),(x:real^2)) =
                    (r1:real) /\
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(x:real^2)) =
                    (r2:real))) =
      (!(c1:real^2) (c2:real^2).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r2:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r1:real) /\
           ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_add:real->real->real) (r2:real) (r1:real) \/
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_abs:real->real)
            ((real_sub:real->real->real) (r2:real) (r1:real)))
           ==> (c1:real^2) = (c2:real^2) /\ (r2:real) = (r1:real) \/
               (?!(x:real^2).
                    (distance:real^2#real^2->real)
                    ((c1:real^2),(x:real^2)) =
                    (r2:real) /\
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(x:real^2)) =
                    (r1:real))) [2]
  proof
    let r2 r1 be real;
    !(c1:real^2) (c2:real^2).
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (r1:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r2:real) /\
    ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
    (real_add:real->real->real) (r1:real) (r2:real) \/
    (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
    (real_abs:real->real) ((real_sub:real->real->real) (r1:real) (r2:real)))
    ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
    (?!(x:real^2).
        (distance:real^2#real^2->real) ((c1:real^2),(x:real^2)) =
        (r1:real) /\
        (distance:real^2#real^2->real) ((c2:real^2),(x:real^2)) =
        (r2:real))) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (r2:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r1:real) /\
    ((distance:real^2#real^2->real) ((c2:real^2),(c1:real^2)) =
    (real_add:real->real->real) (r2:real) (r1:real) \/
    (distance:real^2#real^2->real) ((c2:real^2),(c1:real^2)) =
    (real_abs:real->real) ((real_sub:real->real->real) (r2:real) (r1:real)))
    ==> (c2:real^2) = (c1:real^2) /\ (r2:real) = (r1:real) \/
    (?!(x:real^2).
        (distance:real^2#real^2->real) ((c2:real^2),(x:real^2)) =
        (r2:real) /\
        (distance:real^2#real^2->real) ((c1:real^2),(x:real^2)) =
        (r1:real))) [3]
      by MESON_TAC [DIST_SYM; REAL_ADD_SYM; REAL_ABS_SUB];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x y. P x y <=> Q y x) ==> ((!x y. P x y) <=> (!x y. Q x y))"))),3;
  !(r1:real) (r2:real).
      (!(c1:real^2) (c2:real^2).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r1:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r2:real) /\
           ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_add:real->real->real) (r1:real) (r2:real) \/
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_abs:real->real)
            ((real_sub:real->real->real) (r1:real) (r2:real)))
           ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
               (?!(x:real^2).
                    (distance:real^2#real^2->real)
                    ((c1:real^2),(x:real^2)) =
                    (r1:real) /\
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(x:real^2)) =
                    (r2:real))) =
      (!(c1:real^2) (c2:real^2).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r2:real) /\
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (r1:real) /\
           ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_add:real->real->real) (r2:real) (r1:real) \/
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_abs:real->real)
            ((real_sub:real->real->real) (r2:real) (r1:real)))
           ==> (c1:real^2) = (c2:real^2) /\ (r2:real) = (r1:real) \/
               (?!(x:real^2).
                    (distance:real^2#real^2->real)
                    ((c1:real^2),(x:real^2)) =
                    (r2:real) /\
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(x:real^2)) =
                    (r1:real))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(r1:real) (r2:real).
      (real_le:real->real->bool) (r1:real) (r2:real)
      ==> (!(c1:real^2) (c2:real^2).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r1:real) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (r2:real) /\
               ((distance:real^2#real^2->real)
                ((c1:real^2),(c2:real^2)) =
                (real_add:real->real->real) (r1:real) (r2:real) \/
                (distance:real^2#real^2->real)
                ((c1:real^2),(c2:real^2)) =
                (real_abs:real->real)
                ((real_sub:real->real->real) (r1:real) (r2:real)))
               ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                   (?!(x:real^2).
                        (distance:real^2#real^2->real)
                        ((c1:real^2),(x:real^2)) =
                        (r1:real) /\
                        (distance:real^2#real^2->real)
                        ((c2:real^2),(x:real^2)) =
                        (r2:real))) [5]
  proof
    let r1 r2 be real;
    (real_le:real->real->bool) (r1:real) (r2:real)
    ==> (!(c1:real^2) (c2:real^2).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r1:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r2:real) /\
    ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
    (real_add:real->real->real) (r1:real) (r2:real) \/
    (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
    (real_abs:real->real)
    ((real_sub:real->real->real) (r1:real) (r2:real)))
    ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
       (?!(x:real^2).
            (distance:real^2#real^2->real) ((c1:real^2),(x:real^2)) =
            (r1:real) /\
            (distance:real^2#real^2->real) ((c2:real^2),(x:real^2)) =
            (r2:real))) [6]
    proof
      assume (real_le:real->real->bool) (r1:real) (r2:real) [7];
      !(c1:real^2) (c2:real^2).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (r1:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (r2:real) /\
          ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_add:real->real->real) (r1:real) (r2:real) \/
           (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_abs:real->real)
           ((real_sub:real->real->real) (r1:real) (r2:real)))
          ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
              (?!(x:real^2).
                   (distance:real^2#real^2->real)
                   ((c1:real^2),(x:real^2)) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),(x:real^2)) =
                   (r2:real)) [8]
      proof
        let c1 c2 be real^2;
        (r1:real) = (real_of_num:num->real)0
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r1:real) (r2:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_abs:real->real)
             ((real_sub:real->real->real) (r1:real) (r2:real)))
        ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
            (?!(x:real^2).
                 (distance:real^2#real^2->real)
                 ((c1:real^2),(x:real^2)) =
                 (r1:real) /\
                 (distance:real^2#real^2->real)
                 ((c2:real^2),(x:real^2)) =
                 (r2:real)) [9]
        proof
          assume (r1:real) = (real_of_num:num->real)0 [10];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (r2:real) /\
          ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_add:real->real->real) ((real_of_num:num->real)0)
           (r2:real) \/
           (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_abs:real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)0)
           (r2:real)))
          ==> (c1:real^2) = (c2:real^2) /\
              (real_of_num:num->real)0 = (r2:real) \/
              (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
              (r2:real) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),7,10;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (r2:real) /\
          ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_add:real->real->real) ((real_of_num:num->real)0)
           (r2:real) \/
           (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
           (real_abs:real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)0)
           (r2:real)))
          ==> (c1:real^2) = (c2:real^2) /\
              (real_of_num:num->real)0 = (r2:real) \/
              (distance:real^2#real^2->real) ((c2:real^2),(c1:real^2)) =
              (r2:real) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIST_SYM]),7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [DIST_EQ_0; MESON [] (parse_term "(?!x. a = x /\\ P x) <=> P a")]),7,10,12;
        ~((r1:real) = (real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r1:real) (r2:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_abs:real->real)
             ((real_sub:real->real->real) (r1:real) (r2:real)))
        ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
            (?!(x:real^2).
                 (distance:real^2#real^2->real)
                 ((c1:real^2),(x:real^2)) =
                 (r1:real) /\
                 (distance:real^2#real^2->real)
                 ((c2:real^2),(x:real^2)) =
                 (r2:real)) [13]
        proof
          assume ~((r1:real) = (real_of_num:num->real)0) [14];
          (r2:real) = (real_of_num:num->real)0
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (r1:real) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (r2:real) /\
              ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
               (real_add:real->real->real) (r1:real) (r2:real) \/
               (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
               (real_abs:real->real)
               ((real_sub:real->real->real) (r1:real) (r2:real)))
          ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
              (?!(x:real^2).
                   (distance:real^2#real^2->real)
                   ((c1:real^2),(x:real^2)) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),(x:real^2)) =
                   (r2:real)) [15]
          proof
            assume (r2:real) = (real_of_num:num->real)0 [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,16;
          ~((r2:real) = (real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (r1:real) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (r2:real) /\
              ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
               (real_add:real->real->real) (r1:real) (r2:real) \/
               (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
               (real_abs:real->real)
               ((real_sub:real->real->real) (r1:real) (r2:real)))
          ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
              (?!(x:real^2).
                   (distance:real^2#real^2->real)
                   ((c1:real^2),(x:real^2)) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),(x:real^2)) =
                   (r2:real)) [17]
          proof
            assume ~((r2:real) = (real_of_num:num->real)0) [18];
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_add:real->real->real) (r1:real) (r2:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r2:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r1:real)
            ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r1:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r2:real)) [19]
            proof
              assume (distance:real^2#real^2->real)
                     ((c1:real^2),(c2:real^2)) =
                     (real_add:real->real->real) (r1:real) (r2:real) [20];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r2:real) [21];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r1:real) [22];
              (real_le:real->real->bool) (r1:real) (r2:real)
              ==> ~((r1:real) = (real_of_num:num->real)0)
              ==> ~((r2:real) = (real_of_num:num->real)0)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r1:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r2:real)
              ==> (distance:real^2#real^2->real)
                  ((c1:real^2),(c2:real^2)) =
                  (real_add:real->real->real) (r1:real) (r2:real)
              ==> (real_mul:real->real->real)
                  ((real_div:real->real->real) (r1:real)
                  ((real_add:real->real->real) (r1:real) (r2:real)))
                  ((real_add:real->real->real) (r1:real) (r2:real)) =
                  (r1:real) /\
                  (real_mul:real->real->real)
                  ((real_div:real->real->real) (r2:real)
                  ((real_add:real->real->real) (r1:real) (r2:real)))
                  ((real_add:real->real->real) (r1:real) (r2:real)) =
                  (r2:real) [23] from CONV_TAC REAL_FIELD;
              (real_mul:real->real->real)
              ((real_div:real->real->real) (r1:real)
              ((real_add:real->real->real) (r1:real) (r2:real)))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r1:real) /\
              (real_mul:real->real->real)
              ((real_div:real->real->real) (r2:real)
              ((real_add:real->real->real) (r1:real) (r2:real)))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r2:real) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,22,21,20,23;
              (real_mul:real->real->real)
              ((real_div:real->real->real)
               ((real_abs:real->real) (r1:real))
              ((real_abs:real->real)
              ((real_add:real->real->real) (r1:real) (r2:real))))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r1:real) /\
              (real_mul:real->real->real)
              ((real_div:real->real->real)
               ((real_abs:real->real) (r2:real))
              ((real_abs:real->real)
              ((real_add:real->real->real) (r1:real) (r2:real))))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r2:real) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_LT_IMP_LE; REAL_LT_ADD]),7,14,18,22,21,20,24;
              (real_mul:real->real->real)
              ((real_abs:real->real)
              ((real_div:real->real->real) (r1:real)
              ((real_add:real->real->real) (r1:real) (r2:real))))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r1:real) /\
              (real_mul:real->real->real)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real) (r1:real)
               ((real_add:real->real->real) (r1:real) (r2:real)))
              ((real_of_num:num->real)1)))
              ((real_add:real->real->real) (r1:real) (r2:real)) =
              (r2:real) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NEG;
  REAL_FIELD
    (parse_term
       "&0 < r1 /\\ &0 < r2\n                       ==> r1 / (r1 + r2) - &1 = --r2 / (r1 + r2)")]),7,14,18,22,21,20,25;
              (vector_norm:real^2->real)
              ((real_div:real->real->real) (r1:real)
               ((real_add:real->real->real) (r1:real) (r2:real)) %
               (vector_sub:real^2->real^2->real^2) (c1:real^2)
               (c2:real^2)) =
              (r1:real) /\
              (vector_norm:real^2->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real) (r1:real)
               ((real_add:real->real->real) (r1:real) (r2:real)))
               ((real_of_num:num->real)1) %
               (vector_sub:real^2->real^2->real^2) (c1:real^2)
               (c2:real^2)) =
              (r2:real) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist]),7,14,18,22,21,20,26;
              (distance:real^2#real^2->real)
              ((c1:real^2),
               (vector_add:real^2->real^2->real^2) (c1:real^2)
               ((real_div:real->real->real) (r1:real)
                ((real_add:real->real->real) (r1:real) (r2:real)) %
                (vector_sub:real^2->real^2->real^2) (c2:real^2)
                (c1:real^2))) =
              (r1:real) /\
              (distance:real^2#real^2->real)
              ((c2:real^2),
               (vector_add:real^2->real^2->real^2) (c1:real^2)
               ((real_div:real->real->real) (r1:real)
                ((real_add:real->real->real) (r1:real) (r2:real)) %
                (vector_sub:real^2->real^2->real^2) (c2:real^2)
                (c1:real^2))) =
              (r2:real) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [dist;
  VECTOR_ARITH (parse_term "c1 - (c1 + a % (x - y)):real^2 = a % (y - x)");
  VECTOR_ARITH
    (parse_term "z - (x + a % (z - x)):real^N = (a - &1) % (x - z)")]),7,14,18,22,21,20,27;
              !(y:real^2).
                  (distance:real^2#real^2->real)
                  ((c1:real^2),(y:real^2)) =
                  (r1:real) /\
                  (distance:real^2#real^2->real)
                  ((c2:real^2),(y:real^2)) =
                  (r2:real)
                  ==> (y:real^2) =
                      (vector_add:real^2->real^2->real^2) (c1:real^2)
                      ((real_div:real->real->real) (r1:real)
                       ((real_add:real->real->real) (r1:real)
                       (r2:real)) %
                       (vector_sub:real^2->real^2->real^2) (c2:real^2)
                       (c1:real^2)) [29]
              proof
                let y be real^2;
                (distance:real^2#real^2->real) ((c2:real^2),(y:real^2)) =
                (r2:real)
                ==> (distance:real^2#real^2->real)
                    ((c1:real^2),(y:real^2)) =
                    (r1:real)
                ==> (y:real^2) =
                    (vector_add:real^2->real^2->real^2) (c1:real^2)
                    ((real_div:real->real->real) (r1:real)
                     ((real_add:real->real->real) (r1:real) (r2:real)) %
                     (vector_sub:real^2->real^2->real^2) (c2:real^2)
                     (c1:real^2)) [30]
                proof
                  assume (distance:real^2#real^2->real)
                         ((c2:real^2),(y:real^2)) =
                         (r2:real) [31];
                  assume (distance:real^2#real^2->real)
                         ((c1:real^2),(y:real^2)) =
                         (r1:real) [32];
                  (real_add:real->real->real) (r1:real) (r2:real) =
                  (real_add:real->real->real) (r1:real)
                  ((distance:real^2#real^2->real)
                  ((y:real^2),(c2:real^2))) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIST_SYM]),7,14,18,22,21,20,32,31;
                  (y:real^2) IN
                  (closed_segment:(real^2#real^2)list->real^2->bool)
                  [(c1:real^2),(c2:real^2)] [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM BETWEEN_IN_SEGMENT; between]),7,14,18,22,21,20,32,31,33;
                  !(u:real).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (u:real) /\
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1) /\
                      (y:real^2) =
                      (vector_add:real^2->real^2->real^2)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                       (u:real) %
                       (c1:real^2))
                      ((u:real) % (c2:real^2))
                      ==> (y:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          (c1:real^2)
                          ((real_div:real->real->real) (r1:real)
                           ((real_add:real->real->real) (r1:real)
                           (r2:real)) %
                           (vector_sub:real^2->real^2->real^2)
                           (c2:real^2)
                           (c1:real^2)) [35]
                  proof
                    let u be real;
                    (real_le:real->real->bool) (u:real)
                    ((real_of_num:num->real)1)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (u:real)
                    ==> (y:real^2) =
                        (vector_add:real^2->real^2->real^2)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                         (u:real) %
                         (c1:real^2))
                        ((u:real) % (c2:real^2))
                    ==> (y:real^2) =
                        (vector_add:real^2->real^2->real^2) (c1:real^2)
                        ((real_div:real->real->real) (r1:real)
                         ((real_add:real->real->real) (r1:real)
                         (r2:real)) %
                         (vector_sub:real^2->real^2->real^2)
                         (c2:real^2)
                         (c1:real^2)) [36]
                    proof
                      assume (real_le:real->real->bool) (u:real)
                             ((real_of_num:num->real)1) [37];
                      assume (real_le:real->real->bool)
                             ((real_of_num:num->real)0)
                             (u:real) [38];
                      (real_le:real->real->bool) (u:real)
                      ((real_of_num:num->real)1)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real)
                      ==> (distance:real^2#real^2->real)
                          ((c2:real^2),
                           (vector_add:real^2->real^2->real^2)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                            (u:real) %
                            (c1:real^2))
                           ((u:real) % (c2:real^2))) =
                          (r2:real)
                      ==> (distance:real^2#real^2->real)
                          ((c1:real^2),
                           (vector_add:real^2->real^2->real^2)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                            (u:real) %
                            (c1:real^2))
                           ((u:real) % (c2:real^2))) =
                          (r1:real)
                      ==> (vector_add:real^2->real^2->real^2)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (c1:real^2))
                          ((u:real) % (c2:real^2)) =
                          (vector_add:real^2->real^2->real^2)
                          (c1:real^2)
                          ((real_div:real->real->real) (r1:real)
                           ((real_add:real->real->real) (r1:real)
                           (r2:real)) %
                           (vector_sub:real^2->real^2->real^2)
                           (c2:real^2)
                           (c1:real^2)) [39]
                      proof
                        assume (real_le:real->real->bool) (u:real)
                               ((real_of_num:num->real)1) [40];
                        assume (real_le:real->real->bool)
                               ((real_of_num:num->real)0)
                               (u:real) [41];
                        assume (distance:real^2#real^2->real)
                               ((c2:real^2),
                                (vector_add:real^2->real^2->real^2)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)1)
                                 (u:real) %
                                 (c1:real^2))
                                ((u:real) % (c2:real^2))) =
                               (r2:real) [42];
                        assume (distance:real^2#real^2->real)
                               ((c1:real^2),
                                (vector_add:real^2->real^2->real^2)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)1)
                                 (u:real) %
                                 (c1:real^2))
                                ((u:real) % (c2:real^2))) =
                               (r1:real) [43];
                        (real_mul:real->real->real) (u:real)
                        ((real_add:real->real->real) (r1:real)
                        (r2:real)) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((u:real) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [44]
                        proof
                          assume (real_mul:real->real->real) (u:real)
                                 ((real_add:real->real->real) (r1:real)
                                 (r2:real)) =
                                 (r1:real) [45];
                          (real_le:real->real->bool) (r1:real)
                          (r2:real)
                          ==> ~((r1:real) = (real_of_num:num->real)0)
                          ==> ~((r2:real) = (real_of_num:num->real)0)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (r1:real)
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (r2:real)
                          ==> (distance:real^2#real^2->real)
                              ((c1:real^2),(c2:real^2)) =
                              (real_add:real->real->real) (r1:real)
                              (r2:real)
                          ==> (distance:real^2#real^2->real)
                              ((c2:real^2),
                               (vector_add:real^2->real^2->real^2)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)1)
                                (u:real) %
                                (c1:real^2))
                               ((u:real) % (c2:real^2))) =
                              (r2:real)
                          ==> (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              (u:real)
                          ==> (real_le:real->real->bool) (u:real)
                              ((real_of_num:num->real)1)
                          ==> (real_mul:real->real->real) (u:real)
                              ((real_add:real->real->real) (r1:real)
                              (r2:real)) =
                              (r1:real)
                          ==> (u:real) =
                              (real_div:real->real->real) (r1:real)
                              ((real_add:real->real->real) (r1:real)
                              (r2:real)) [46] from CONV_TAC REAL_FIELD;
                          (u:real) =
                          (real_div:real->real->real) (r1:real)
                          ((real_add:real->real->real) (r1:real)
                          (r2:real)) [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,22,21,20,42,41,40,45,46;
                          ((%):real->real^2->real^2) (u:real) =
                          ((%):real->real^2->real^2)
                          ((real_div:real->real->real) (r1:real)
                          ((real_add:real->real->real) (r1:real)
                          (r2:real))) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,14,18,22,21,20,42,41,40,45,47;
                          (u:real) %
                          (vector_sub:real^2->real^2->real^2)
                          (c2:real^2)
                          (c1:real^2) =
                          (real_div:real->real->real) (r1:real)
                          ((real_add:real->real->real) (r1:real)
                          (r2:real)) %
                          (vector_sub:real^2->real^2->real^2)
                          (c2:real^2)
                          (c1:real^2) [49]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),7,14,18,22,21,20,42,41,40,45,48;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,14,18,22,21,20,42,41,40,45,49;
                        (vector_norm:real^2->real)
                        ((u:real) %
                         (vector_sub:real^2->real^2->real^2)
                         (c1:real^2)
                         (c2:real^2)) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((u:real) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist; real_abs]),7,14,18,22,21,20,42,41,40,44;
                        (vector_norm:real^2->real)
                        ((vector_neg:real^2->real^2)
                        ((u:real) %
                         (vector_sub:real^2->real^2->real^2)
                         (c2:real^2)
                         (c1:real^2))) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((u:real) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "--(a % (x - y)):real^N = a % (y - x)")]),7,14,18,22,21,20,42,41,40,50;
                        (vector_norm:real^2->real)
                        ((u:real) %
                         (vector_sub:real^2->real^2->real^2)
                         (c2:real^2)
                         (c1:real^2)) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((u:real) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NORM_NEG]),7,14,18,22,21,20,42,41,40,51;
                        (distance:real^2#real^2->real)
                        ((c1:real^2),
                         (vector_add:real^2->real^2->real^2)
                         (c1:real^2)
                         ((u:real) %
                          (vector_sub:real^2->real^2->real^2)
                          (c2:real^2)
                          (c1:real^2))) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((u:real) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(x:real^2,x + y) = norm y")]),7,14,18,22,21,20,42,41,40,52;
                        (distance:real^2#real^2->real)
                        ((c1:real^2),
                         (vector_add:real^2->real^2->real^2)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                          (u:real) %
                          (c1:real^2))
                         ((u:real) % (c2:real^2))) =
                        (r1:real)
                        ==> (vector_add:real^2->real^2->real^2)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (c1:real^2))
                            ((u:real) % (c2:real^2)) =
                            (vector_add:real^2->real^2->real^2)
                            (c1:real^2)
                            ((real_div:real->real->real) (r1:real)
                             ((real_add:real->real->real) (r1:real)
                             (r2:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c2:real^2)
                             (c1:real^2)) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "(&1 - u) % c1 + u % c2:real^N = c1 + u % (c2 - c1)")]),7,14,18,22,21,20,42,41,40,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist(c1:real^2,(&1 - u) % c1 + u % c2) = r1")),7,14,18,22,21,20,43,42,41,40,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,14,18,22,21,20,32,31,38,37,39;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),7,14,18,22,21,20,32,31,36;
                  (?(u:real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (u:real) /\
                       (real_le:real->real->bool) (u:real)
                       ((real_of_num:num->real)1) /\
                       (y:real^2) =
                       (vector_add:real^2->real^2->real^2)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)1)
                        (u:real) %
                        (c1:real^2))
                       ((u:real) % (c2:real^2)))
                  ==> (y:real^2) =
                      (vector_add:real^2->real^2->real^2) (c1:real^2)
                      ((real_div:real->real->real) (r1:real)
                       ((real_add:real->real->real) (r1:real)
                       (r2:real)) %
                       (vector_sub:real^2->real^2->real^2) (c2:real^2)
                       (c1:real^2)) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real") MP_TAC)),7,14,18,22,21,20,32,31,35;
                  (y:real^2) IN
                  (closed_segment:(real^2#real^2)list->real^2->bool)
                  [(c1:real^2),(c2:real^2)]
                  ==> (y:real^2) =
                      (vector_add:real^2->real^2->real^2) (c1:real^2)
                      ((real_div:real->real->real) (r1:real)
                       ((real_add:real->real->real) (r1:real)
                       (r2:real)) %
                       (vector_sub:real^2->real^2->real^2) (c2:real^2)
                       (c1:real^2)) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT]),7,14,18,22,21,20,32,31,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(y:real^2) IN segment[c1,c2]") MP_TAC),7,14,18,22,21,20,32,31,34,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,14,18,22,21,20,30;
              ((distance:real^2#real^2->real)
               ((c1:real^2),
                (vector_add:real^2->real^2->real^2) (c1:real^2)
                ((real_div:real->real->real) (r1:real)
                 ((real_add:real->real->real) (r1:real) (r2:real)) %
                 (vector_sub:real^2->real^2->real^2) (c2:real^2)
                 (c1:real^2))) =
               (r1:real) /\
               (distance:real^2#real^2->real)
               ((c2:real^2),
                (vector_add:real^2->real^2->real^2) (c1:real^2)
                ((real_div:real->real->real) (r1:real)
                 ((real_add:real->real->real) (r1:real) (r2:real)) %
                 (vector_sub:real^2->real^2->real^2) (c2:real^2)
                 (c1:real^2))) =
               (r2:real)) /\
              (!(y:real^2).
                   (distance:real^2#real^2->real)
                   ((c1:real^2),(y:real^2)) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),(y:real^2)) =
                   (r2:real)
                   ==> (y:real^2) =
                       (vector_add:real^2->real^2->real^2) (c1:real^2)
                       ((real_div:real->real->real) (r1:real)
                        ((real_add:real->real->real) (r1:real)
                        (r2:real)) %
                        (vector_sub:real^2->real^2->real^2) (c2:real^2)
                        (c1:real^2))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,14,18,22,21,20,28,29;
              ?(x:real^2).
                  ((distance:real^2#real^2->real)
                   ((c1:real^2),(x:real^2)) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),(x:real^2)) =
                   (r2:real)) /\
                  (!(y:real^2).
                       (distance:real^2#real^2->real)
                       ((c1:real^2),(y:real^2)) =
                       (r1:real) /\
                       (distance:real^2#real^2->real)
                       ((c2:real^2),(y:real^2)) =
                       (r2:real)
                       ==> (y:real^2) = (x:real^2)) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c1 + r1 / (r1 + r2) % (c2 - c1):real^2")),7,14,18,22,21,20,57;
              ?!(x:real^2).
                  (distance:real^2#real^2->real)
                  ((c1:real^2),(x:real^2)) =
                  (r1:real) /\
                  (distance:real^2#real^2->real)
                  ((c2:real^2),(x:real^2)) =
                  (r2:real) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),7,14,18,22,21,20,58;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,14,18,22,21,20,59;
            (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
            (real_sub:real->real->real) (r2:real) (r1:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r2:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r1:real)
            ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r1:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r2:real)) [60]
            proof
              assume (distance:real^2#real^2->real)
                     ((c1:real^2),(c2:real^2)) =
                     (real_sub:real->real->real) (r2:real) (r1:real) [61];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r2:real) [62];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r1:real) [63];
              (r1:real) = (r2:real)
              ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                  (?!(x:real^2).
                       (distance:real^2#real^2->real)
                       ((c1:real^2),(x:real^2)) =
                       (r1:real) /\
                       (distance:real^2#real^2->real)
                       ((c2:real^2),(x:real^2)) =
                       (r2:real)) [64]
              proof
                assume (r1:real) = (r2:real) [65];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SUB_REFL; DIST_EQ_0]),7,14,18,63,62,61,65;
              ~((r1:real) = (r2:real))
              ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                  (?!(x:real^2).
                       (distance:real^2#real^2->real)
                       ((c1:real^2),(x:real^2)) =
                       (r1:real) /\
                       (distance:real^2#real^2->real)
                       ((c2:real^2),(x:real^2)) =
                       (r2:real)) [66]
              proof
                assume ~((r1:real) = (r2:real)) [67];
                (real_lt:real->real->bool) (r1:real) (r2:real) [68]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,18,63,62,61,67;
                (real_lt:real->real->bool) (r1:real) (r2:real)
                ==> (?!(x:real^2).
                         (distance:real^2#real^2->real)
                         ((c1:real^2),(x:real^2)) =
                         (r1:real) /\
                         (distance:real^2#real^2->real)
                         ((c2:real^2),(x:real^2)) =
                         (r2:real)) [69]
                proof
                  assume (real_lt:real->real->bool) (r1:real) (r2:real) [70];
                  (real_le:real->real->bool) (r1:real) (r2:real)
                  ==> ~((r1:real) = (real_of_num:num->real)0)
                  ==> ~((r2:real) = (real_of_num:num->real)0)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (r1:real)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (r2:real)
                  ==> (distance:real^2#real^2->real)
                      ((c1:real^2),(c2:real^2)) =
                      (real_sub:real->real->real) (r2:real) (r1:real)
                  ==> ~((r1:real) = (r2:real))
                  ==> (real_lt:real->real->bool) (r1:real) (r2:real)
                  ==> (real_mul:real->real->real)
                      ((real_div:real->real->real) (r1:real)
                      ((real_sub:real->real->real) (r2:real) (r1:real)))
                      ((real_sub:real->real->real) (r2:real) (r1:real)) =
                      (r1:real) /\
                      (real_mul:real->real->real)
                      ((real_div:real->real->real) (r2:real)
                      ((real_sub:real->real->real) (r2:real) (r1:real)))
                      ((real_sub:real->real->real) (r2:real) (r1:real)) =
                      (r2:real) [71] from CONV_TAC REAL_FIELD;
                  (real_mul:real->real->real)
                  ((real_div:real->real->real) (r1:real)
                  ((real_sub:real->real->real) (r2:real) (r1:real)))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r1:real) /\
                  (real_mul:real->real->real)
                  ((real_div:real->real->real) (r2:real)
                  ((real_sub:real->real->real) (r2:real) (r1:real)))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r2:real) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,63,62,61,67,70,71;
                  (real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (r1:real))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (r2:real) (r1:real))))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r1:real) /\
                  (real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (r2:real))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (r2:real) (r1:real))))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r2:real) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_SUB_LE; REAL_LT_IMP_LE]),7,14,18,63,62,61,67,70,72;
                  (real_mul:real->real->real)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_div:real->real->real) (r2:real)
                  ((real_sub:real->real->real) (r2:real) (r1:real)))))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r1:real) /\
                  (real_mul:real->real->real)
                  ((real_abs:real->real)
                  ((real_div:real->real->real) (r2:real)
                  ((real_sub:real->real->real) (r2:real) (r1:real))))
                  ((real_sub:real->real->real) (r2:real) (r1:real)) =
                  (r2:real) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NEG;
  REAL_FIELD
    (parse_term "r1 < r2 ==> &1 - r2 / (r2 - r1) = --(r1 / (r2 - r1))")]),7,14,18,63,62,61,67,70,73;
                  (vector_norm:real^2->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                   ((real_div:real->real->real) (r2:real)
                   ((real_sub:real->real->real) (r2:real) (r1:real))) %
                   (vector_sub:real^2->real^2->real^2) (c1:real^2)
                   (c2:real^2)) =
                  (r1:real) /\
                  (vector_norm:real^2->real)
                  ((vector_neg:real^2->real^2)
                  ((real_div:real->real->real) (r2:real)
                   ((real_sub:real->real->real) (r2:real) (r1:real)) %
                   (vector_sub:real^2->real^2->real^2) (c1:real^2)
                   (c2:real^2))) =
                  (r2:real) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; NORM_NEG; GSYM dist]),7,14,18,63,62,61,67,70,74;
                  (distance:real^2#real^2->real)
                  ((c1:real^2),
                   (vector_add:real^2->real^2->real^2) (c2:real^2)
                   ((real_div:real->real->real) (r2:real)
                    ((real_sub:real->real->real) (r2:real) (r1:real)) %
                    (vector_sub:real^2->real^2->real^2) (c1:real^2)
                    (c2:real^2))) =
                  (r1:real) /\
                  (distance:real^2#real^2->real)
                  ((c2:real^2),
                   (vector_add:real^2->real^2->real^2) (c2:real^2)
                   ((real_div:real->real->real) (r2:real)
                    ((real_sub:real->real->real) (r2:real) (r1:real)) %
                    (vector_sub:real^2->real^2->real^2) (c1:real^2)
                    (c2:real^2))) =
                  (r2:real) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [dist;
  VECTOR_ARITH
    (parse_term
       "c1 - (c1 + a % (x - y)):real^2 = --(a % (x - y)) /\\\n             c1 - (c2 + a % (c1 - c2)):real^2 = (&1 - a) % (c1 - c2)")]),7,14,18,63,62,61,67,70,75;
                  !(y:real^2).
                      (distance:real^2#real^2->real)
                      ((c1:real^2),(y:real^2)) =
                      (r1:real) /\
                      (distance:real^2#real^2->real)
                      ((c2:real^2),(y:real^2)) =
                      (r2:real)
                      ==> (y:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          (c2:real^2)
                          ((real_div:real->real->real) (r2:real)
                           ((real_sub:real->real->real) (r2:real)
                           (r1:real)) %
                           (vector_sub:real^2->real^2->real^2)
                           (c1:real^2)
                           (c2:real^2)) [77]
                  proof
                    let y be real^2;
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(y:real^2)) =
                    (r2:real)
                    ==> (distance:real^2#real^2->real)
                        ((c1:real^2),(y:real^2)) =
                        (r1:real)
                    ==> (y:real^2) =
                        (vector_add:real^2->real^2->real^2) (c2:real^2)
                        ((real_div:real->real->real) (r2:real)
                         ((real_sub:real->real->real) (r2:real)
                         (r1:real)) %
                         (vector_sub:real^2->real^2->real^2)
                         (c1:real^2)
                         (c2:real^2)) [78]
                    proof
                      assume (distance:real^2#real^2->real)
                             ((c2:real^2),(y:real^2)) =
                             (r2:real) [79];
                      assume (distance:real^2#real^2->real)
                             ((c1:real^2),(y:real^2)) =
                             (r1:real) [80];
                      (r2:real) =
                      (real_add:real->real->real)
                      ((distance:real^2#real^2->real)
                      ((c1:real^2),(c2:real^2)))
                      (r1:real) [81]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,18,63,62,61,67,70,80,79;
                      (r2:real) =
                      (real_add:real->real->real)
                      ((distance:real^2#real^2->real)
                      ((c2:real^2),(c1:real^2)))
                      (r1:real) [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),7,14,18,63,62,61,67,70,80,79,81;
                      (c1:real^2) IN
                      (closed_segment:(real^2#real^2)list->real^2->bool)
                      [(c2:real^2),(y:real^2)] [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM BETWEEN_IN_SEGMENT; between]),7,14,18,63,62,61,67,70,80,79,82;
                      !(u:real).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (u:real) /\
                          (real_le:real->real->bool) (u:real)
                          ((real_of_num:num->real)1) /\
                          (c1:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                           (u:real) %
                           (c2:real^2))
                          ((u:real) % (y:real^2))
                          ==> (y:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              (c2:real^2)
                              ((real_div:real->real->real) (r2:real)
                               ((real_sub:real->real->real) (r2:real)
                               (r1:real)) %
                               (vector_sub:real^2->real^2->real^2)
                               (c1:real^2)
                               (c2:real^2)) [84]
                      proof
                        let u be real;
                        (real_le:real->real->bool) (u:real)
                        ((real_of_num:num->real)1)
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (u:real)
                        ==> (c1:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            ((real_sub:real->real->real)
                             ((real_of_num:num->real)1)
                             (u:real) %
                             (c2:real^2))
                            ((u:real) % (y:real^2))
                        ==> (y:real^2) =
                            (vector_add:real^2->real^2->real^2)
                            (c2:real^2)
                            ((real_div:real->real->real) (r2:real)
                             ((real_sub:real->real->real) (r2:real)
                             (r1:real)) %
                             (vector_sub:real^2->real^2->real^2)
                             (c1:real^2)
                             (c2:real^2)) [85]
                        proof
                          assume (real_le:real->real->bool) (u:real)
                                 ((real_of_num:num->real)1) [86];
                          assume (real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (u:real) [87];
                          (u:real) = (real_of_num:num->real)0
                          ==> (c1:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              ((real_sub:real->real->real)
                               ((real_of_num:num->real)1)
                               (u:real) %
                               (c2:real^2))
                              ((u:real) % (y:real^2))
                          ==> (y:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              (c2:real^2)
                              ((real_div:real->real->real) (r2:real)
                               ((real_sub:real->real->real) (r2:real)
                               (r1:real)) %
                               (vector_sub:real^2->real^2->real^2)
                               (c1:real^2)
                               (c2:real^2)) [88]
                          proof
                            assume (u:real) = (real_of_num:num->real)0 [89];
                            (c1:real^2) = (c2:real^2)
                            ==> (y:real^2) =
                                (vector_add:real^2->real^2->real^2)
                                (c2:real^2)
                                ((real_div:real->real->real) (r2:real)
                                 ((real_sub:real->real->real) (r2:real)
                                 (r1:real)) %
                                 (vector_sub:real^2->real^2->real^2)
                                 (c1:real^2)
                                 (c2:real^2)) [90]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIST_EQ_0; REAL_SUB_0]),7,14,18,63,62,61,67,70,80,79,87,86,89;
                            (c1:real^2) =
                            (real_of_num:num->real)1 % (c2:real^2)
                            ==> (y:real^2) =
                                (vector_add:real^2->real^2->real^2)
                                (c2:real^2)
                                ((real_div:real->real->real) (r2:real)
                                 ((real_sub:real->real->real) (r2:real)
                                 (r1:real)) %
                                 (vector_sub:real^2->real^2->real^2)
                                 (c1:real^2)
                                 (c2:real^2)) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_LID]),7,14,18,63,62,61,67,70,80,79,87,86,89,90;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_LZERO; VECTOR_ADD_RID; REAL_SUB_RZERO]),7,14,18,63,62,61,67,70,80,79,87,86,89,91;
                          ~((u:real) = (real_of_num:num->real)0)
                          ==> (c1:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              ((real_sub:real->real->real)
                               ((real_of_num:num->real)1)
                               (u:real) %
                               (c2:real^2))
                              ((u:real) % (y:real^2))
                          ==> (y:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              (c2:real^2)
                              ((real_div:real->real->real) (r2:real)
                               ((real_sub:real->real->real) (r2:real)
                               (r1:real)) %
                               (vector_sub:real^2->real^2->real^2)
                               (c1:real^2)
                               (c2:real^2)) [92]
                          proof
                            assume ~((u:real) =
                                     (real_of_num:num->real)0) [93];
                            ~((u:real) = (real_of_num:num->real)0)
                            ==> (real_le:real->real->bool) (u:real)
                                ((real_of_num:num->real)1)
                            ==> (real_le:real->real->bool)
                                ((real_of_num:num->real)0)
                                (u:real)
                            ==> (distance:real^2#real^2->real)
                                ((c2:real^2),(y:real^2)) =
                                (r2:real)
                            ==> (distance:real^2#real^2->real)
                                ((vector_add:real^2->real^2->real^2)
                                 ((real_sub:real->real->real)
                                  ((real_of_num:num->real)1)
                                  (u:real) %
                                  (c2:real^2))
                                 ((u:real) % (y:real^2)),
                                 (y:real^2)) =
                                (r1:real)
                            ==> (real_lt:real->real->bool) (r1:real)
                                (r2:real)
                            ==> ~((r1:real) = (r2:real))
                            ==> (distance:real^2#real^2->real)
                                ((vector_add:real^2->real^2->real^2)
                                 ((real_sub:real->real->real)
                                  ((real_of_num:num->real)1)
                                  (u:real) %
                                  (c2:real^2))
                                 ((u:real) % (y:real^2)),
                                 (c2:real^2)) =
                                (real_sub:real->real->real) (r2:real)
                                (r1:real)
                            ==> (y:real^2) =
                                (vector_add:real^2->real^2->real^2)
                                (c2:real^2)
                                ((real_div:real->real->real) (r2:real)
                                 ((real_sub:real->real->real) (r2:real)
                                 (r1:real)) %
                                 (vector_sub:real^2->real^2->real^2)
                                 ((vector_add:real^2->real^2->real^2)
                                  ((real_sub:real->real->real)
                                   ((real_of_num:num->real)1)
                                   (u:real) %
                                   (c2:real^2))
                                 ((u:real) % (y:real^2)))
                                 (c2:real^2)) [94]
                            proof
                              assume ~((u:real) =
                                       (real_of_num:num->real)0) [95];
                              assume (real_le:real->real->bool)
                                     (u:real)
                                     ((real_of_num:num->real)1) [96];
                              assume (real_le:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (u:real) [97];
                              assume (distance:real^2#real^2->real)
                                     ((c2:real^2),(y:real^2)) =
                                     (r2:real) [98];
                              assume (distance:real^2#real^2->real)
                                     ((vector_add:real^2->real^2->real^2)
                                      ((real_sub:real->real->real)
                                       ((real_of_num:num->real)1)
                                       (u:real) %
                                       (c2:real^2))
                                      ((u:real) % (y:real^2)),
                                      (y:real^2)) =
                                     (r1:real) [99];
                              assume (real_lt:real->real->bool)
                                     (r1:real)
                                     (r2:real) [100];
                              assume ~((r1:real) = (r2:real)) [101];
                              assume (distance:real^2#real^2->real)
                                     ((vector_add:real^2->real^2->real^2)
                                      ((real_sub:real->real->real)
                                       ((real_of_num:num->real)1)
                                       (u:real) %
                                       (c2:real^2))
                                      ((u:real) % (y:real^2)),
                                      (c2:real^2)) =
                                     (real_sub:real->real->real)
                                     (r2:real)
                                     (r1:real) [102];
                              (real_le:real->real->bool) (r1:real)
                              (r2:real)
                              ==> ~((r1:real) =
                                    (real_of_num:num->real)0)
                              ==> ~((r2:real) =
                                    (real_of_num:num->real)0)
                              ==> (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (r1:real)
                              ==> (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (r2:real)
                              ==> ~((r1:real) = (r2:real))
                              ==> (real_lt:real->real->bool) (r1:real)
                                  (r2:real)
                              ==> (distance:real^2#real^2->real)
                                  ((vector_add:real^2->real^2->real^2)
                                   ((real_sub:real->real->real)
                                    ((real_of_num:num->real)1)
                                    (u:real) %
                                    (c2:real^2))
                                   ((u:real) % (y:real^2)),
                                   (y:real^2)) =
                                  (r1:real)
                              ==> (distance:real^2#real^2->real)
                                  ((c2:real^2),(y:real^2)) =
                                  (r2:real)
                              ==> (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (u:real)
                              ==> (real_le:real->real->bool) (u:real)
                                  ((real_of_num:num->real)1)
                              ==> ~((u:real) =
                                    (real_of_num:num->real)0)
                              ==> (real_sub:real->real->real)
                                  ((real_of_num:num->real)1)
                                  ((real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    (r2:real)
                                   ((real_mul:real->real->real)
                                    (u:real)
                                   (r2:real)))
                                  (u:real)) =
                                  (real_of_num:num->real)0 [103]
                                from CONV_TAC REAL_FIELD;
                              (real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real) (r2:real)
                               ((real_mul:real->real->real) (u:real)
                               (r2:real)))
                              (u:real)) =
                              (real_of_num:num->real)0 [104]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,63,62,101,100,99,98,97,96,95,103;
                              (real_sub:real->real->real)
                              ((real_of_num:num->real)1)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real) (r2:real)
                               ((real_mul:real->real->real) (u:real)
                               (r2:real)))
                              (u:real)) =
                              (real_of_num:num->real)0 \/
                              (vector_sub:real^2->real^2->real^2)
                              (y:real^2)
                              (c2:real^2) =
                              (vec:num->real^2) 0 [105]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),7,14,18,63,62,101,100,99,98,97,96,95,104;
                              (y:real^2) =
                              (vector_add:real^2->real^2->real^2)
                              (c2:real^2)
                              ((real_div:real->real->real) (r2:real)
                               ((real_mul:real->real->real) (u:real)
                               (r2:real)) %
                               (u:real) %
                               (vector_sub:real^2->real^2->real^2)
                               (y:real^2)
                               (c2:real^2)) [106]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_MUL_EQ_0;
  VECTOR_ARITH
    (parse_term
       "y:real^2 = c + u % v % (y - c) <=>\n        (&1 - u * v) % (y - c) = vec 0")]),7,14,18,63,62,101,100,99,98,97,96,95,105;
                              (real_mul:real->real->real) (u:real)
                              (r2:real) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (u:real) %
                                   (vector_sub:real^2->real^2->real^2)
                                   (y:real^2)
                                   (c2:real^2)) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,14,18,63,62,101,100,99,98,97,96,95,106;
                              (real_mul:real->real->real) (u:real)
                              (r2:real) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    (c2:real^2)
                                   ((u:real) %
                                    (vector_sub:real^2->real^2->real^2)
                                    (y:real^2)
                                    (c2:real^2)))
                                   (c2:real^2)) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "c + v % ((c + u % (y - c)) - c):real^2 = c + v % u % (y - c)")]),7,14,18,63,62,101,100,99,98,97,96,95,107;
                              (vector_norm:real^2->real)
                              ((u:real) %
                               (vector_sub:real^2->real^2->real^2)
                               (c2:real^2)
                               (y:real^2)) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    (c2:real^2)
                                   ((u:real) %
                                    (vector_sub:real^2->real^2->real^2)
                                    (y:real^2)
                                    (c2:real^2)))
                                   (c2:real^2)) [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist; real_abs]),7,14,18,63,62,101,100,99,98,97,96,95,108;
                              (vector_norm:real^2->real)
                              ((vector_neg:real^2->real^2)
                              ((u:real) %
                               (vector_sub:real^2->real^2->real^2)
                               (y:real^2)
                               (c2:real^2))) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    (c2:real^2)
                                   ((u:real) %
                                    (vector_sub:real^2->real^2->real^2)
                                    (y:real^2)
                                    (c2:real^2)))
                                   (c2:real^2)) [110]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "--(a % (x - y)):real^N = a % (y - x)")]),7,14,18,63,62,101,100,99,98,97,96,95,109;
                              (vector_norm:real^2->real)
                              ((u:real) %
                               (vector_sub:real^2->real^2->real^2)
                               (y:real^2)
                               (c2:real^2)) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    (c2:real^2)
                                   ((u:real) %
                                    (vector_sub:real^2->real^2->real^2)
                                    (y:real^2)
                                    (c2:real^2)))
                                   (c2:real^2)) [111]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NORM_NEG]),7,14,18,63,62,101,100,99,98,97,96,95,110;
                              (distance:real^2#real^2->real)
                              ((vector_add:real^2->real^2->real^2)
                               (c2:real^2)
                               ((u:real) %
                                (vector_sub:real^2->real^2->real^2)
                                (y:real^2)
                                (c2:real^2)),
                               (c2:real^2)) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    (c2:real^2)
                                   ((u:real) %
                                    (vector_sub:real^2->real^2->real^2)
                                    (y:real^2)
                                    (c2:real^2)))
                                   (c2:real^2)) [112]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(x + y:real^2,x) = norm y")]),7,14,18,63,62,101,100,99,98,97,96,95,111;
                              (distance:real^2#real^2->real)
                              ((vector_add:real^2->real^2->real^2)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)1)
                                (u:real) %
                                (c2:real^2))
                               ((u:real) % (y:real^2)),
                               (c2:real^2)) =
                              (real_sub:real->real->real) (r2:real)
                              (r1:real)
                              ==> (y:real^2) =
                                  (vector_add:real^2->real^2->real^2)
                                  (c2:real^2)
                                  ((real_div:real->real->real)
                                   (r2:real)
                                   ((real_sub:real->real->real)
                                    (r2:real)
                                   (r1:real)) %
                                   (vector_sub:real^2->real^2->real^2)
                                   ((vector_add:real^2->real^2->real^2)
                                    ((real_sub:real->real->real)
                                     ((real_of_num:num->real)1)
                                     (u:real) %
                                     (c2:real^2))
                                   ((u:real) % (y:real^2)))
                                   (c2:real^2)) [113]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "(&1 - u) % c1 + u % c2:real^N = c1 + u % (c2 - c1)")]),7,14,18,63,62,101,100,99,98,97,96,95,112;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist((&1 - u) % c2 + u % y:real^2,c2) = r2 - r1")),7,14,18,63,62,102,101,100,99,98,97,96,95,113;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,14,18,63,62,61,67,70,80,79,87,86,93,94;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u = &0")),7,14,18,63,62,61,67,70,80,79,87,86,88,92;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),7,14,18,63,62,61,67,70,80,79,85;
                      (?(u:real).
                           (real_le:real->real->bool)
                           ((real_of_num:num->real)0)
                           (u:real) /\
                           (real_le:real->real->bool) (u:real)
                           ((real_of_num:num->real)1) /\
                           (c1:real^2) =
                           (vector_add:real^2->real^2->real^2)
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                            (u:real) %
                            (c2:real^2))
                           ((u:real) % (y:real^2)))
                      ==> (y:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          (c2:real^2)
                          ((real_div:real->real->real) (r2:real)
                           ((real_sub:real->real->real) (r2:real)
                           (r1:real)) %
                           (vector_sub:real^2->real^2->real^2)
                           (c1:real^2)
                           (c2:real^2)) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real") MP_TAC)),7,14,18,63,62,61,67,70,80,79,84;
                      (c1:real^2) IN
                      (closed_segment:(real^2#real^2)list->real^2->bool)
                      [(c2:real^2),(y:real^2)]
                      ==> (y:real^2) =
                          (vector_add:real^2->real^2->real^2)
                          (c2:real^2)
                          ((real_div:real->real->real) (r2:real)
                           ((real_sub:real->real->real) (r2:real)
                           (r1:real)) %
                           (vector_sub:real^2->real^2->real^2)
                           (c1:real^2)
                           (c2:real^2)) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT]),7,14,18,63,62,61,67,70,80,79,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(c1:real^2) IN segment[c2,y]") MP_TAC),7,14,18,63,62,61,67,70,80,79,83,115;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,14,18,63,62,61,67,70,78;
                  ((distance:real^2#real^2->real)
                   ((c1:real^2),
                    (vector_add:real^2->real^2->real^2) (c2:real^2)
                    ((real_div:real->real->real) (r2:real)
                     ((real_sub:real->real->real) (r2:real) (r1:real)) %
                     (vector_sub:real^2->real^2->real^2) (c1:real^2)
                     (c2:real^2))) =
                   (r1:real) /\
                   (distance:real^2#real^2->real)
                   ((c2:real^2),
                    (vector_add:real^2->real^2->real^2) (c2:real^2)
                    ((real_div:real->real->real) (r2:real)
                     ((real_sub:real->real->real) (r2:real) (r1:real)) %
                     (vector_sub:real^2->real^2->real^2) (c1:real^2)
                     (c2:real^2))) =
                   (r2:real)) /\
                  (!(y:real^2).
                       (distance:real^2#real^2->real)
                       ((c1:real^2),(y:real^2)) =
                       (r1:real) /\
                       (distance:real^2#real^2->real)
                       ((c2:real^2),(y:real^2)) =
                       (r2:real)
                       ==> (y:real^2) =
                           (vector_add:real^2->real^2->real^2)
                           (c2:real^2)
                           ((real_div:real->real->real) (r2:real)
                            ((real_sub:real->real->real) (r2:real)
                            (r1:real)) %
                            (vector_sub:real^2->real^2->real^2)
                            (c1:real^2)
                            (c2:real^2))) [116]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,14,18,63,62,61,67,70,76,77;
                  ?(x:real^2).
                      ((distance:real^2#real^2->real)
                       ((c1:real^2),(x:real^2)) =
                       (r1:real) /\
                       (distance:real^2#real^2->real)
                       ((c2:real^2),(x:real^2)) =
                       (r2:real)) /\
                      (!(y:real^2).
                           (distance:real^2#real^2->real)
                           ((c1:real^2),(y:real^2)) =
                           (r1:real) /\
                           (distance:real^2#real^2->real)
                           ((c2:real^2),(y:real^2)) =
                           (r2:real)
                           ==> (y:real^2) = (x:real^2)) [117]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c2 + r2 / (r2 - r1) % (c1 - c2):real^2")),7,14,18,63,62,61,67,70,116;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),7,14,18,63,62,61,67,70,117;
                ?!(x:real^2).
                    (distance:real^2#real^2->real)
                    ((c1:real^2),(x:real^2)) =
                    (r1:real) /\
                    (distance:real^2#real^2->real)
                    ((c2:real^2),(x:real^2)) =
                    (r2:real) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r1 < r2") ASSUME_TAC),7,14,18,63,62,61,67,68,69;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,14,18,63,62,61,67,118;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "r1:real = r2")),7,14,18,63,62,61,64,66;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r1:real) (r2:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_sub:real->real->real) (r2:real) (r1:real))
            ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r1:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r2:real)) [119]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),7,14,18,19,60;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r1:real) (r2:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_sub:real->real->real) (r2:real) (r1:real))
            ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r1:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r2:real)) [120]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LE_LT]),7,14,18,119;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "r1 <= r2 ==> abs(r1 - r2) = r2 - r1")]),7,14,18,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "r2 = &0")),7,14,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "r1 = &0")),7,9,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  (!(r1:real) (r2:real).
       (!(c1:real^2) (c2:real^2).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r1:real) (r2:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_abs:real->real)
             ((real_sub:real->real->real) (r1:real) (r2:real)))
            ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r1:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r2:real))) =
       (!(c1:real^2) (c2:real^2).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r2:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (r1:real) /\
            ((distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_add:real->real->real) (r2:real) (r1:real) \/
             (distance:real^2#real^2->real) ((c1:real^2),(c2:real^2)) =
             (real_abs:real->real)
             ((real_sub:real->real->real) (r2:real) (r1:real)))
            ==> (c1:real^2) = (c2:real^2) /\ (r2:real) = (r1:real) \/
                (?!(x:real^2).
                     (distance:real^2#real^2->real)
                     ((c1:real^2),(x:real^2)) =
                     (r2:real) /\
                     (distance:real^2#real^2->real)
                     ((c2:real^2),(x:real^2)) =
                     (r1:real)))) /\
  (!(r1:real) (r2:real).
       (real_le:real->real->bool) (r1:real) (r2:real)
       ==> (!(c1:real^2) (c2:real^2).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (r1:real) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (r2:real) /\
                ((distance:real^2#real^2->real)
                 ((c1:real^2),(c2:real^2)) =
                 (real_add:real->real->real) (r1:real) (r2:real) \/
                 (distance:real^2#real^2->real)
                 ((c1:real^2),(c2:real^2)) =
                 (real_abs:real->real)
                 ((real_sub:real->real->real) (r1:real) (r2:real)))
                ==> (c1:real^2) = (c2:real^2) /\ (r1:real) = (r2:real) \/
                    (?!(x:real^2).
                         (distance:real^2#real^2->real)
                         ((c1:real^2),(x:real^2)) =
                         (r1:real) /\
                         (distance:real^2#real^2->real)
                         ((c2:real^2),(x:real^2)) =
                         (r2:real)))) [121]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_WLOG_LE),121;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*                       Feuerbach's theorem                                 *)
(*                                                                           *)
(* Given a non-degenerate triangle abc, let the circle passing through       *)
(* the midpoints of its sides (the "9 point circle") have center "ncenter"   *)
(* and radius "nradius". Now suppose the circle with center "icenter" and    *)
(* radius "iradius" is tangent to three sides (either internally or          *)
(* externally to one side and two produced sides), meaning that it's either  *)
(* the inscribed circle or one of the three escribed circles. Then the two   *)
(* circles are tangent to each other, i.e. either they are identical or they *)
(* touch at exactly one point.                                               *)
(* ------------------------------------------------------------------------- *)

let FEUERBACH = prove
 (`!a b c mbc mac mab pbc pac pab ncenter icenter nradius iradius.
      ~(collinear {a,b,c}) /\
      midpoint(a,b) = mab /\
      midpoint(b,c) = mbc /\
      midpoint(c,a) = mac /\
      dist(ncenter,mbc) = nradius /\
      dist(ncenter,mac) = nradius /\
      dist(ncenter,mab) = nradius /\
      dist(icenter,pbc) = iradius /\
      dist(icenter,pac) = iradius /\
      dist(icenter,pab) = iradius /\
      collinear {a,b,pab} /\ orthogonal (a - b) (icenter - pab) /\
      collinear {b,c,pbc} /\ orthogonal (b - c) (icenter - pbc) /\
      collinear {a,c,pac} /\ orthogonal (a - c) (icenter - pac)
      ==> ncenter = icenter /\ nradius = iradius \/
          ?!x:real^2. dist(ncenter,x) = nradius /\ dist(icenter,x) = iradius`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CIRCLES_TANGENT THEN
  POP_ASSUM MP_TAC THEN MAP_EVERY (fun t ->
   ASM_CASES_TAC t THENL [ALL_TAC; ASM_MESON_TAC[DIST_POS_LE]])
   [`&0 <= nradius`; `&0 <= iradius`] THEN
  ASM_REWRITE_TAC[dist; NORM_EQ_SQUARE] THEN
  ASM_SIMP_TAC[REAL_LE_ADD; REAL_ABS_POS; GSYM NORM_POW_2; GSYM dist] THEN
  REWRITE_TAC[REAL_POW2_ABS] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e <=> b /\ c /\ d /\ a /\ e`] THEN
  GEOM_ORIGIN_TAC `a:real^2` THEN
  GEOM_NORMALIZE_TAC `b:real^2` THEN CONJ_TAC THENL
   [REWRITE_TAC[INSERT_AC; COLLINEAR_2]; ALL_TAC] THEN
  GEOM_BASIS_MULTIPLE_TAC 1 `b:real^2` THEN
  SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH; real_abs] THEN
  GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[REAL_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_LID] THEN
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC)) THEN
  REWRITE_TAC[COLLINEAR_3_2D] THEN
  REWRITE_TAC[orthogonal; dist; NORM_POW_2] THEN
  ASM_REWRITE_TAC[midpoint] THEN
  REWRITE_TAC[DOT_2; DOT_LSUB; DOT_RSUB] THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VEC_COMPONENT;
           VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* As a little bonus, verify that the circle passing through the             *)
(* midpoints of the sides is indeed a 9-point circle, i.e. it passes         *)
(* through the feet of the altitudes and the midpoints of the lines joining  *)
(* the vertices to the orthocenter (where the alititudes intersect).         *)
(* ------------------------------------------------------------------------- *)

let NINE_POINT_CIRCLE_1 = Miz3_inline.prove
 (`!a b c:real^2 mbc mac mab fbc fac fab ncenter nradius.
      ~(collinear {a,b,c}) /\
      midpoint(a,b) = mab /\
      midpoint(b,c) = mbc /\
      midpoint(c,a) = mac /\
      dist(ncenter,mbc) = nradius /\
      dist(ncenter,mac) = nradius /\
      dist(ncenter,mab) = nradius /\
      collinear {a,b,fab} /\ orthogonal (a - b) (c - fab) /\
      collinear {b,c,fbc} /\ orthogonal (b - c) (a - fbc) /\
      collinear {c,a,fac} /\ orthogonal (c - a) (b - fac)
      ==> dist(ncenter,fab) = nradius /\
          dist(ncenter,fbc) = nradius /\
          dist(ncenter,fac) = nradius`,
  ("@binding:100/feuerbach.ml:160:4:NINE_POINT_CIRCLE_1:0", {miz|!(a:real^2) b c mbc mac mab fbc fac fab ncenter nradius. (~collinear {a, b, c} /\
midpoint (a,b) = mab /\
midpoint (b,c) = mbc /\
midpoint (c,a) = mac /\
dist (ncenter,mbc) = nradius /\
dist (ncenter,mac) = nradius /\
dist (ncenter,mab) = nradius /\
collinear {a, b, fab} /\
orthogonal (a - b) (c - fab) /\
collinear {b, c, fbc} /\
orthogonal (b - c) (a - fbc) /\
collinear {c, a, fac} /\
orthogonal (c - a) (b - fac)
==> dist (ncenter,fab) = nradius /\
    dist (ncenter,fbc) = nradius /\
    dist (ncenter,fac) = nradius)
proof
  let a b c mbc mac mab fbc fac fab ncenter be real^2;
  let nradius be real;
  now [sufficient2]
    assume mab = midpoint (a,b) [hyp];
    assume mbc = midpoint (b,c) [hyp2];
    assume mac = midpoint (c,a) [hyp3];
    thus ~collinear {a, b, c} /\
    dist (ncenter,mbc) = nradius /\
    dist (ncenter,mac) = nradius /\
    dist (ncenter,mab) = nradius /\
    collinear {a, b, fab} /\
    orthogonal (a - b) (c - fab) /\
    collinear {b, c, fbc} /\
    orthogonal (b - c) (a - fbc) /\
    collinear {c, a, fac} /\
    orthogonal (c - a) (b - fac)
    ==> dist (ncenter,fab) = nradius /\
        dist (ncenter,fbc) = nradius /\
        dist (ncenter,fac) = nradius
    proof
      ~((c$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (c$2 - a$2)) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * inv (&2) * (b$1 + c$1) +
        ncenter$2 * inv (&2) * (b$2 + c$2)) -
       (((inv (&2) * (b$1 + c$1)) * ncenter$1 +
         (inv (&2) * (b$2 + c$2)) * ncenter$2) -
        ((inv (&2) * (b$1 + c$1)) * inv (&2) * (b$1 + c$1) +
         (inv (&2) * (b$2 + c$2)) * inv (&2) * (b$2 + c$2))) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * inv (&2) * (c$1 + a$1) +
        ncenter$2 * inv (&2) * (c$2 + a$2)) -
       (((inv (&2) * (c$1 + a$1)) * ncenter$1 +
         (inv (&2) * (c$2 + a$2)) * ncenter$2) -
        ((inv (&2) * (c$1 + a$1)) * inv (&2) * (c$1 + a$1) +
         (inv (&2) * (c$2 + a$2)) * inv (&2) * (c$2 + a$2))) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * inv (&2) * (a$1 + b$1) +
        ncenter$2 * inv (&2) * (a$2 + b$2)) -
       (((inv (&2) * (a$1 + b$1)) * ncenter$1 +
         (inv (&2) * (a$2 + b$2)) * ncenter$2) -
        ((inv (&2) * (a$1 + b$1)) * inv (&2) * (a$1 + b$1) +
         (inv (&2) * (a$2 + b$2)) * inv (&2) * (a$2 + b$2))) =
       nradius pow 2) /\
      (fab$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (fab$2 - a$2) /\
      (a$1 * c$1 + a$2 * c$2) -
      (a$1 * fab$1 + a$2 * fab$2) -
      ((b$1 * c$1 + b$2 * c$2) - (b$1 * fab$1 + b$2 * fab$2)) =
      &0 /\
      (fbc$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (fbc$2 - b$2) /\
      (b$1 * a$1 + b$2 * a$2) -
      (b$1 * fbc$1 + b$2 * fbc$2) -
      ((c$1 * a$1 + c$2 * a$2) - (c$1 * fbc$1 + c$2 * fbc$2)) =
      &0 /\
      (fac$1 - c$1) * (a$2 - c$2) = (a$1 - c$1) * (fac$2 - c$2) /\
      (c$1 * b$1 + c$2 * b$2) -
      (c$1 * fac$1 + c$2 * fac$2) -
      ((a$1 * b$1 + a$2 * b$2) - (a$1 * fac$1 + a$2 * fac$2)) =
      &0
      ==> (&0 <= nradius /\
           (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
           (ncenter$1 * fab$1 + ncenter$2 * fab$2) -
           ((fab$1 * ncenter$1 + fab$2 * ncenter$2) -
            (fab$1 * fab$1 + fab$2 * fab$2)) =
           nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
           (ncenter$1 * fbc$1 + ncenter$2 * fbc$2) -
           ((fbc$1 * ncenter$1 + fbc$2 * ncenter$2) -
            (fbc$1 * fbc$1 + fbc$2 * fbc$2)) =
           nradius pow 2) /\
          &0 <= nradius /\
          (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
          (ncenter$1 * fac$1 + ncenter$2 * fac$2) -
          ((fac$1 * ncenter$1 + fac$2 * ncenter$2) -
           (fac$1 * fac$1 + fac$2 * fac$2)) =
          nradius pow 2 [sufficient8] by (SIMP_TAC [] THEN CONV_TAC REAL_RING), hyp, hyp2, hyp3;
      ~((c$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (c$2 - a$2)) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * (inv (&2) % (b + c))$1 +
        ncenter$2 * (inv (&2) % (b + c))$2) -
       (((inv (&2) % (b + c))$1 * ncenter$1 +
         (inv (&2) % (b + c))$2 * ncenter$2) -
        ((inv (&2) % (b + c))$1 * (inv (&2) % (b + c))$1 +
         (inv (&2) % (b + c))$2 * (inv (&2) % (b + c))$2)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * (inv (&2) % (c + a))$1 +
        ncenter$2 * (inv (&2) % (c + a))$2) -
       (((inv (&2) % (c + a))$1 * ncenter$1 +
         (inv (&2) % (c + a))$2 * ncenter$2) -
        ((inv (&2) % (c + a))$1 * (inv (&2) % (c + a))$1 +
         (inv (&2) % (c + a))$2 * (inv (&2) % (c + a))$2)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
       (ncenter$1 * (inv (&2) % (a + b))$1 +
        ncenter$2 * (inv (&2) % (a + b))$2) -
       (((inv (&2) % (a + b))$1 * ncenter$1 +
         (inv (&2) % (a + b))$2 * ncenter$2) -
        ((inv (&2) % (a + b))$1 * (inv (&2) % (a + b))$1 +
         (inv (&2) % (a + b))$2 * (inv (&2) % (a + b))$2)) =
       nradius pow 2) /\
      (fab$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (fab$2 - a$2) /\
      (a$1 * c$1 + a$2 * c$2) -
      (a$1 * fab$1 + a$2 * fab$2) -
      ((b$1 * c$1 + b$2 * c$2) - (b$1 * fab$1 + b$2 * fab$2)) =
      &0 /\
      (fbc$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (fbc$2 - b$2) /\
      (b$1 * a$1 + b$2 * a$2) -
      (b$1 * fbc$1 + b$2 * fbc$2) -
      ((c$1 * a$1 + c$2 * a$2) - (c$1 * fbc$1 + c$2 * fbc$2)) =
      &0 /\
      (fac$1 - c$1) * (a$2 - c$2) = (a$1 - c$1) * (fac$2 - c$2) /\
      (c$1 * b$1 + c$2 * b$2) -
      (c$1 * fac$1 + c$2 * fac$2) -
      ((a$1 * b$1 + a$2 * b$2) - (a$1 * fac$1 + a$2 * fac$2)) =
      &0
      ==> (&0 <= nradius /\
           (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
           (ncenter$1 * fab$1 + ncenter$2 * fab$2) -
           ((fab$1 * ncenter$1 + fab$2 * ncenter$2) -
            (fab$1 * fab$1 + fab$2 * fab$2)) =
           nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
           (ncenter$1 * fbc$1 + ncenter$2 * fbc$2) -
           ((fbc$1 * ncenter$1 + fbc$2 * ncenter$2) -
            (fbc$1 * fbc$1 + fbc$2 * fbc$2)) =
           nradius pow 2) /\
          &0 <= nradius /\
          (ncenter$1 * ncenter$1 + ncenter$2 * ncenter$2) -
          (ncenter$1 * fac$1 + ncenter$2 * fac$2) -
          ((fac$1 * ncenter$1 + fac$2 * ncenter$2) -
           (fac$1 * fac$1 + fac$2 * fac$2)) =
          nradius pow 2 [sufficient7] by REWRITE_TAC
        [VECTOR_ADD_COMPONENT;
        VECTOR_SUB_COMPONENT;
        VECTOR_MUL_COMPONENT;
        VEC_COMPONENT], sufficient8;
      ~((c$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (c$2 - a$2)) /\
      (&0 <= nradius /\
       (ncenter - inv (&2) % (b + c)) dot (ncenter - inv (&2) % (b + c)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - inv (&2) % (c + a)) dot (ncenter - inv (&2) % (c + a)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - inv (&2) % (a + b)) dot (ncenter - inv (&2) % (a + b)) =
       nradius pow 2) /\
      (fab$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (fab$2 - a$2) /\
      (a - b) dot (c - fab) = &0 /\
      (fbc$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (fbc$2 - b$2) /\
      (b - c) dot (a - fbc) = &0 /\
      (fac$1 - c$1) * (a$2 - c$2) = (a$1 - c$1) * (fac$2 - c$2) /\
      (c - a) dot (b - fac) = &0
      ==> (&0 <= nradius /\
           (ncenter - fab) dot (ncenter - fab) = nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter - fbc) dot (ncenter - fbc) = nradius pow 2) /\
          &0 <= nradius /\
          (ncenter - fac) dot (ncenter - fac) = nradius pow 2 [sufficient6] by REWRITE_TAC [DOT_2; DOT_LSUB; DOT_RSUB], sufficient7;
      ~((c$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (c$2 - a$2)) /\
      (&0 <= nradius /\
       (ncenter - midpoint (b,c)) dot (ncenter - midpoint (b,c)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (c,a)) dot (ncenter - midpoint (c,a)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (a,b)) dot (ncenter - midpoint (a,b)) =
       nradius pow 2) /\
      (fab$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (fab$2 - a$2) /\
      (a - b) dot (c - fab) = &0 /\
      (fbc$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (fbc$2 - b$2) /\
      (b - c) dot (a - fbc) = &0 /\
      (fac$1 - c$1) * (a$2 - c$2) = (a$1 - c$1) * (fac$2 - c$2) /\
      (c - a) dot (b - fac) = &0
      ==> (&0 <= nradius /\
           (ncenter - fab) dot (ncenter - fab) = nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter - fbc) dot (ncenter - fbc) = nradius pow 2) /\
          &0 <= nradius /\
          (ncenter - fac) dot (ncenter - fac) = nradius pow 2 [sufficient5] by ASM_REWRITE_TAC [midpoint], hyp, hyp2, hyp3, sufficient6;
      ~((c$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (c$2 - a$2)) /\
      (&0 <= nradius /\
       (ncenter - midpoint (b,c)) dot (ncenter - midpoint (b,c)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (c,a)) dot (ncenter - midpoint (c,a)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (a,b)) dot (ncenter - midpoint (a,b)) =
       nradius pow 2) /\
      (fab$1 - a$1) * (b$2 - a$2) = (b$1 - a$1) * (fab$2 - a$2) /\
      orthogonal (a - b) (c - fab) /\
      (fbc$1 - b$1) * (c$2 - b$2) = (c$1 - b$1) * (fbc$2 - b$2) /\
      orthogonal (b - c) (a - fbc) /\
      (fac$1 - c$1) * (a$2 - c$2) = (a$1 - c$1) * (fac$2 - c$2) /\
      orthogonal (c - a) (b - fac)
      ==> (&0 <= nradius /\
           (ncenter - fab) dot (ncenter - fab) = nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter - fbc) dot (ncenter - fbc) = nradius pow 2) /\
          &0 <= nradius /\
          (ncenter - fac) dot (ncenter - fac) = nradius pow 2 [sufficient4] by REWRITE_TAC [orthogonal; dist; NORM_POW_2], sufficient5;
      ~collinear {a, b, c} /\
      (&0 <= nradius /\
       (ncenter - midpoint (b,c)) dot (ncenter - midpoint (b,c)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (c,a)) dot (ncenter - midpoint (c,a)) =
       nradius pow 2) /\
      (&0 <= nradius /\
       (ncenter - midpoint (a,b)) dot (ncenter - midpoint (a,b)) =
       nradius pow 2) /\
      collinear {a, b, fab} /\
      orthogonal (a - b) (c - fab) /\
      collinear {b, c, fbc} /\
      orthogonal (b - c) (a - fbc) /\
      collinear {c, a, fac} /\
      orthogonal (c - a) (b - fac)
      ==> (&0 <= nradius /\
           (ncenter - fab) dot (ncenter - fab) = nradius pow 2) /\
          (&0 <= nradius /\
           (ncenter - fbc) dot (ncenter - fbc) = nradius pow 2) /\
          &0 <= nradius /\
          (ncenter - fac) dot (ncenter - fac) = nradius pow 2 [sufficient3] by REWRITE_TAC [COLLINEAR_3_2D], sufficient4;
    qed by ASM_REWRITE_TAC [dist; NORM_EQ_SQUARE; REAL_POS], hyp, hyp2, hyp3, sufficient3;
  end;
  midpoint (a,b) = mab /\
  midpoint (b,c) = mbc /\
  midpoint (c,a) = mac /\
  ~collinear {a, b, c} /\
  dist (ncenter,mbc) = nradius /\
  dist (ncenter,mac) = nradius /\
  dist (ncenter,mab) = nradius /\
  collinear {a, b, fab} /\
  orthogonal (a - b) (c - fab) /\
  collinear {b, c, fbc} /\
  orthogonal (b - c) (a - fbc) /\
  collinear {c, a, fac} /\
  orthogonal (c - a) (b - fac)
  ==> dist (ncenter,fab) = nradius /\
      dist (ncenter,fbc) = nradius /\
      dist (ncenter,fac) = nradius [sufficient] by REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) MP_TAC)), sufficient2;
qed by ONCE_REWRITE_TAC
  [TAUT
     `a /\ b /\ c /\ d /\ e <=> b /\ c /\ d /\ a /\ e`], sufficient;
|miz}));;

let NINE_POINT_CIRCLE_2 = Miz3_inline.prove
 (`!a b c:real^2 mbc mac mab fbc fac fab ncenter nradius.
      ~(collinear {a,b,c}) /\
      midpoint(a,b) = mab /\
      midpoint(b,c) = mbc /\
      midpoint(c,a) = mac /\
      dist(ncenter,mbc) = nradius /\
      dist(ncenter,mac) = nradius /\
      dist(ncenter,mab) = nradius /\
      collinear {a,b,fab} /\ orthogonal (a - b) (c - fab) /\
      collinear {b,c,fbc} /\ orthogonal (b - c) (a - fbc) /\
      collinear {c,a,fac} /\ orthogonal (c - a) (b - fac) /\
      collinear {oc,a,fbc} /\ collinear {oc,b,fac} /\ collinear{oc,c,fab}
      ==> dist(ncenter,midpoint(oc,a)) = nradius /\
          dist(ncenter,midpoint(oc,b)) = nradius /\
          dist(ncenter,midpoint(oc,c)) = nradius`,
  ("@binding:100/feuerbach.ml:187:4:NINE_POINT_CIRCLE_2:0", {miz|parameter oc be real^2;
!(a:real^2) (b:real^2) (c:real^2) (mbc:real^2) (mac:real^2) (mab:real^2) 
    (fbc:real^2) (fac:real^2) (fab:real^2) (ncenter:real^2) (nradius:real).
    ~(collinear:(real^2->bool)->bool)
     {(a:real^2), (b:real^2), (c:real^2)} /\
    (midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2)) =
    (mab:real^2) /\
    (midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2)) =
    (mbc:real^2) /\
    (midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2)) =
    (mac:real^2) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mbc:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mac:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mab:real^2)) =
    (nradius:real) /\
    (collinear:(real^2->bool)->bool)
    {(a:real^2), (b:real^2), (fab:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
    (collinear:(real^2->bool)->bool)
    {(b:real^2), (c:real^2), (fbc:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
    (collinear:(real^2->bool)->bool)
    {(c:real^2), (a:real^2), (fac:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
    (collinear:(real^2->bool)->bool)
    {(oc:real^2), (a:real^2), (fbc:real^2)} /\
    (collinear:(real^2->bool)->bool)
    {(oc:real^2), (b:real^2), (fac:real^2)} /\
    (collinear:(real^2->bool)->bool)
    {(oc:real^2), (c:real^2), (fab:real^2)}
    ==> (distance:real^2#real^2->real)
        ((ncenter:real^2),
         (midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
        (nradius:real) /\
        (distance:real^2#real^2->real)
        ((ncenter:real^2),
         (midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
        (nradius:real) /\
        (distance:real^2#real^2->real)
        ((ncenter:real^2),
         (midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
        (nradius:real) [1]
proof
  !(mbc:real^2) (mac:real^2) (mab:real^2) (fbc:real^2) (fac:real^2) (fab:real^2) 
      (a:real^2) (b:real^2) (ncenter:real^2) (c:real^2) (nradius:real).
      ~(collinear:(real^2->bool)->bool)
       {(a:real^2), (b:real^2), (c:real^2)} /\
      (midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2)) =
      (mab:real^2) /\
      (midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2)) =
      (mbc:real^2) /\
      (midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2)) =
      (mac:real^2) /\
      (distance:real^2#real^2->real) ((ncenter:real^2),(mbc:real^2)) =
      (nradius:real) /\
      (distance:real^2#real^2->real) ((ncenter:real^2),(mac:real^2)) =
      (nradius:real) /\
      (distance:real^2#real^2->real) ((ncenter:real^2),(mab:real^2)) =
      (nradius:real) /\
      (collinear:(real^2->bool)->bool)
      {(a:real^2), (b:real^2), (fab:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(b:real^2), (c:real^2), (fbc:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(c:real^2), (a:real^2), (fac:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (a:real^2), (fbc:real^2)} /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (b:real^2), (fac:real^2)} /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (c:real^2), (fab:real^2)}
      ==> (distance:real^2#real^2->real)
          ((ncenter:real^2),
           (midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
          (nradius:real) /\
          (distance:real^2#real^2->real)
          ((ncenter:real^2),
           (midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
          (nradius:real) /\
          (distance:real^2#real^2->real)
          ((ncenter:real^2),
           (midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
          (nradius:real) [2]
  proof
    let mbc mac mab fbc fac fab a b ncenter c be real^2;
    let nradius be real;
    (mac:real^2) = (midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))
    ==> (mbc:real^2) = (midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))
    ==> (mab:real^2) = (midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))
    ==> ~(collinear:(real^2->bool)->bool) {(a:real^2), (b:real^2), (c:real^2)} /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mbc:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mac:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mab:real^2)) =
    (nradius:real) /\
    (collinear:(real^2->bool)->bool) {(a:real^2), (b:real^2), (fab:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
    (collinear:(real^2->bool)->bool) {(b:real^2), (c:real^2), (fbc:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
    (collinear:(real^2->bool)->bool) {(c:real^2), (a:real^2), (fac:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (a:real^2), (fbc:real^2)} /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (b:real^2), (fac:real^2)} /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (c:real^2), (fab:real^2)}
    ==> (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
    (nradius:real) /\
    (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
    (nradius:real) /\
    (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
    (nradius:real) [3]
    proof
      assume (mac:real^2) =
             (midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2)) [4];
      assume (mbc:real^2) =
             (midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2)) [5];
      assume (mab:real^2) =
             (midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2)) [6];
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fab:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fab:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fbc:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fbc:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fac:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fac:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((ncenter:real^2)$1)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((a:real^2)$1))))
          ((real_mul:real->real->real) ((ncenter:real^2)$2)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((a:real^2)$2))))))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((a:real^2)$1)))
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((a:real^2)$2)))
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((a:real^2)$1)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((a:real^2)$1))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((a:real^2)$2)))
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((a:real^2)$2)))))) =
          (real_pow:real->num->real) (nradius:real) 2 /\
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((ncenter:real^2)$1)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((b:real^2)$1))))
          ((real_mul:real->real->real) ((ncenter:real^2)$2)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((b:real^2)$2))))))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((b:real^2)$1)))
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((b:real^2)$2)))
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((b:real^2)$1)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((b:real^2)$1))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((b:real^2)$2)))
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((b:real^2)$2)))))) =
          (real_pow:real->num->real) (nradius:real) 2 /\
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((ncenter:real^2)$1)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((c:real^2)$1))))
          ((real_mul:real->real->real) ((ncenter:real^2)$2)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2))))))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((c:real^2)$1)))
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((c:real^2)$2)))
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((c:real^2)$1)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((c:real^2)$1))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2)))
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2)))))) =
          (real_pow:real->num->real) (nradius:real) 2 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RING),6,5,4;
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$1) ((c:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$1) ((a:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1))))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2))))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)))
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1)))
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$1) ((b:real^2)$1))))
       ((real_mul:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
       ((real_mul:real->real->real)
        ((real_inv:real->real) ((real_of_num:num->real)2))
       ((real_add:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fab:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fab:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fbc:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fbc:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fac:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fac:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((ncenter:real^2)$1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real) ((ncenter:real^2)$2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((a:real^2)$1))))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((a:real^2)$2))))))
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_inv:real->real) ((real_of_num:num->real)2))
              ((real_add:real->real->real) ((oc:real^2)$1)
              ((a:real^2)$1)))
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$2)
             ((a:real^2)$2)))
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((a:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((a:real^2)$1))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((a:real^2)$2)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((a:real^2)$2)))))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((ncenter:real^2)$1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real) ((ncenter:real^2)$2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((b:real^2)$1))))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((b:real^2)$2))))))
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_inv:real->real) ((real_of_num:num->real)2))
              ((real_add:real->real->real) ((oc:real^2)$1)
              ((b:real^2)$1)))
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$2)
             ((b:real^2)$2)))
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((b:real^2)$1)))
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((b:real^2)$1))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((b:real^2)$2)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((b:real^2)$2)))))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((ncenter:real^2)$1)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((c:real^2)$1))))
          ((real_mul:real->real->real) ((ncenter:real^2)$2)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2))))))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_inv:real->real) ((real_of_num:num->real)2))
             ((real_add:real->real->real) ((oc:real^2)$1)
             ((c:real^2)$1)))
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$2)
            ((c:real^2)$2)))
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) ((real_of_num:num->real)2))
            ((real_add:real->real->real) ((oc:real^2)$1)
            ((c:real^2)$1)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$1) ((c:real^2)$1))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)2))
           ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2)))
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_add:real->real->real) ((oc:real^2)$2) ((c:real^2)$2)))))) =
          (real_pow:real->num->real) (nradius:real) 2 [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),6,5,4,7;
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
         1))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
        2))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          (((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
           1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
          2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
          1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
         1))
       ((real_mul:real->real->real)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
         2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2))$
        2)))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
         1))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
        2))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          (((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
           1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
          2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
          1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
         1))
       ((real_mul:real->real->real)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
         2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2))$
        2)))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((ncenter:real^2)$1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real) ((ncenter:real^2)$2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((ncenter:real^2)$1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
         1))
       ((real_mul:real->real->real) ((ncenter:real^2)$2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
        2))))
       ((real_sub:real->real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          (((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
           1)
         ((ncenter:real^2)$1))
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
          2)
        ((ncenter:real^2)$2)))
       ((real_add:real->real->real)
        ((real_mul:real->real->real)
         (((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
          1)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
         1))
       ((real_mul:real->real->real)
        (((real_inv:real->real) ((real_of_num:num->real)2) %
          (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
         2)
       (((real_inv:real->real) ((real_of_num:num->real)2) %
         (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2))$
        2)))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fab:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((c:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((c:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fab:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fab:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((b:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((b:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((b:real^2)$2) ((fbc:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((a:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fbc:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fbc:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((c:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((c:real^2)$2) ((fac:real^2)$2))))
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((real_mul:real->real->real) ((a:real^2)$1) ((b:real^2)$1))
       ((real_mul:real->real->real) ((a:real^2)$2) ((b:real^2)$2)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((a:real^2)$1) ((fac:real^2)$1))
      ((real_mul:real->real->real) ((a:real^2)$2) ((fac:real^2)$2)))) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((ncenter:real^2)$1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real) ((ncenter:real^2)$2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (a:real^2))$
             1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (a:real^2))$
            2))))
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              (((real_inv:real->real) ((real_of_num:num->real)2) %
                (vector_add:real^2->real^2->real^2) (oc:real^2)
                (a:real^2))$
               1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real)
             (((real_inv:real->real) ((real_of_num:num->real)2) %
               (vector_add:real^2->real^2->real^2) (oc:real^2)
               (a:real^2))$
              2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             (((real_inv:real->real) ((real_of_num:num->real)2) %
               (vector_add:real^2->real^2->real^2) (oc:real^2)
               (a:real^2))$
              1)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (a:real^2))$
             1))
           ((real_mul:real->real->real)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (a:real^2))$
             2)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (a:real^2))$
            2)))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) ((ncenter:real^2)$1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real) ((ncenter:real^2)$2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (b:real^2))$
             1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (b:real^2))$
            2))))
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              (((real_inv:real->real) ((real_of_num:num->real)2) %
                (vector_add:real^2->real^2->real^2) (oc:real^2)
                (b:real^2))$
               1)
             ((ncenter:real^2)$1))
            ((real_mul:real->real->real)
             (((real_inv:real->real) ((real_of_num:num->real)2) %
               (vector_add:real^2->real^2->real^2) (oc:real^2)
               (b:real^2))$
              2)
            ((ncenter:real^2)$2)))
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             (((real_inv:real->real) ((real_of_num:num->real)2) %
               (vector_add:real^2->real^2->real^2) (oc:real^2)
               (b:real^2))$
              1)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (b:real^2))$
             1))
           ((real_mul:real->real->real)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (b:real^2))$
             2)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (b:real^2))$
            2)))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((ncenter:real^2)$1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real) ((ncenter:real^2)$2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((ncenter:real^2)$1)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2))$
            1))
          ((real_mul:real->real->real) ((ncenter:real^2)$2)
          (((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2))$
           2))))
          ((real_sub:real->real->real)
           ((real_add:real->real->real)
            ((real_mul:real->real->real)
             (((real_inv:real->real) ((real_of_num:num->real)2) %
               (vector_add:real^2->real^2->real^2) (oc:real^2)
               (c:real^2))$
              1)
            ((ncenter:real^2)$1))
           ((real_mul:real->real->real)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (c:real^2))$
             2)
           ((ncenter:real^2)$2)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            (((real_inv:real->real) ((real_of_num:num->real)2) %
              (vector_add:real^2->real^2->real^2) (oc:real^2)
              (c:real^2))$
             1)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2))$
            1))
          ((real_mul:real->real->real)
           (((real_inv:real->real) ((real_of_num:num->real)2) %
             (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2))$
            2)
          (((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2))$
           2)))) =
          (real_pow:real->num->real) (nradius:real) 2 [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_SUB_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT]),6,5,4,8;
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2)) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (b:real^2) (c:real^2)) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2)) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (c:real^2) (a:real^2)) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2)) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((real_inv:real->real) ((real_of_num:num->real)2) %
        (vector_add:real^2->real^2->real^2) (a:real^2) (b:real^2)) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2) dot
      (vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2) dot
      (vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2) dot
      (vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (a:real^2)) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (a:real^2)) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (b:real^2)) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((real_inv:real->real) ((real_of_num:num->real)2) %
            (vector_add:real^2->real^2->real^2) (oc:real^2) (b:real^2)) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2)) dot
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((real_inv:real->real) ((real_of_num:num->real)2) %
           (vector_add:real^2->real^2->real^2) (oc:real^2) (c:real^2)) =
          (real_pow:real->num->real) (nradius:real) 2 [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DOT_2; DOT_LSUB; DOT_RSUB]),6,5,4,9;
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2) dot
      (vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2) dot
      (vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2) dot
      (vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2) =
      (real_of_num:num->real)0 /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) dot
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
          (real_pow:real->num->real) (nradius:real) 2 [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [midpoint]),6,5,4,10;
      ~((real_mul:real->real->real)
        ((real_sub:real->real->real) ((c:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
        (real_mul:real->real->real)
        ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
        ((real_sub:real->real->real) ((c:real^2)$2) ((a:real^2)$2))) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((a:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((a:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((a:real^2)$2)) /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((b:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((b:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((b:real^2)$2)) /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((c:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((c:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((c:real^2)$2)) /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fbc:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((a:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((a:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fbc:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fac:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((b:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((b:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fac:real^2)$2) ((oc:real^2)$2)) /\
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((fab:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((c:real^2)$2) ((oc:real^2)$2)) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real) ((c:real^2)$1) ((oc:real^2)$1))
      ((real_sub:real->real->real) ((fab:real^2)$2) ((oc:real^2)$2))
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) dot
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
          (real_pow:real->num->real) (nradius:real) 2 [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [orthogonal; dist; NORM_POW_2]),6,5,4,11;
      ~(collinear:(real^2->bool)->bool)
       {(a:real^2), (b:real^2), (c:real^2)} /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       (nradius:real) /\
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) dot
       (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
       ((midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2))) =
       (real_pow:real->num->real) (nradius:real) 2) /\
      (collinear:(real^2->bool)->bool)
      {(a:real^2), (b:real^2), (fab:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(b:real^2), (c:real^2), (fbc:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
      ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(c:real^2), (a:real^2), (fac:real^2)} /\
      (orthogonal:real^2->real^2->bool)
      ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
      ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (a:real^2), (fbc:real^2)} /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (b:real^2), (fac:real^2)} /\
      (collinear:(real^2->bool)->bool)
      {(oc:real^2), (c:real^2), (fab:real^2)}
      ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          ((real_le:real->real->bool) ((real_of_num:num->real)0)
           (nradius:real) /\
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) dot
           (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
           ((midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
           (real_pow:real->num->real) (nradius:real) 2) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (nradius:real) /\
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) dot
          (vector_sub:real^2->real^2->real^2) (ncenter:real^2)
          ((midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
          (real_pow:real->num->real) (nradius:real) 2 [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_3_2D]),6,5,4,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [dist; NORM_EQ_SQUARE; REAL_POS]),6,5,4,13;
    (midpoint:real^2#real^2->real^2) ((a:real^2),(b:real^2)) = (mab:real^2) /\
    (midpoint:real^2#real^2->real^2) ((b:real^2),(c:real^2)) = (mbc:real^2) /\
    (midpoint:real^2#real^2->real^2) ((c:real^2),(a:real^2)) = (mac:real^2) /\
    ~(collinear:(real^2->bool)->bool) {(a:real^2), (b:real^2), (c:real^2)} /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mbc:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mac:real^2)) =
    (nradius:real) /\
    (distance:real^2#real^2->real) ((ncenter:real^2),(mab:real^2)) =
    (nradius:real) /\
    (collinear:(real^2->bool)->bool) {(a:real^2), (b:real^2), (fab:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (b:real^2))
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (fab:real^2)) /\
    (collinear:(real^2->bool)->bool) {(b:real^2), (c:real^2), (fbc:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (c:real^2))
    ((vector_sub:real^2->real^2->real^2) (a:real^2) (fbc:real^2)) /\
    (collinear:(real^2->bool)->bool) {(c:real^2), (a:real^2), (fac:real^2)} /\
    (orthogonal:real^2->real^2->bool)
    ((vector_sub:real^2->real^2->real^2) (c:real^2) (a:real^2))
    ((vector_sub:real^2->real^2->real^2) (b:real^2) (fac:real^2)) /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (a:real^2), (fbc:real^2)} /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (b:real^2), (fac:real^2)} /\
    (collinear:(real^2->bool)->bool) {(oc:real^2), (c:real^2), (fab:real^2)}
    ==> (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(a:real^2))) =
    (nradius:real) /\
    (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(b:real^2))) =
    (nradius:real) /\
    (distance:real^2#real^2->real)
    ((ncenter:real^2),
    (midpoint:real^2#real^2->real^2) ((oc:real^2),(c:real^2))) =
    (nradius:real) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) MP_TAC))),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term "a /\\ b /\\ c /\\ d /\\ e <=> b /\\ c /\\ d /\\ a /\\ e")]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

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
  ("@binding:100/feuerbach.ml:11:4:CIRCLES_TANGENT:0", {miz|!r1 r2 c1 c2.
    real_le (real_of_num 0) r1 /\
    real_le (real_of_num 0) r2 /\
    ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
     (distance :real^2#real^2->real) (c1,c2) =
     real_abs (real_sub r1 r2))
    ==> c1 = c2 /\ r1 = r2 \/
        (?!x.
             (distance :real^2#real^2->real) (c1,x) = r1 /\
             (distance :real^2#real^2->real) (c2,x) = r2) [1]
proof
  !r2 r1.
      (!c1 c2.
           real_le (real_of_num 0) r1 /\
           real_le (real_of_num 0) r2 /\
           ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
            (distance :real^2#real^2->real) (c1,c2) =
            real_abs (real_sub r1 r2))
           ==> c1 = c2 /\ r1 = r2 \/
               (?!x.
                    (distance :real^2#real^2->real) (c1,x) = r1 /\
                    (distance :real^2#real^2->real) (c2,x) = r2)) =
      (!c1 c2.
           real_le (real_of_num 0) r2 /\
           real_le (real_of_num 0) r1 /\
           ((distance :real^2#real^2->real) (c1,c2) = real_add r2 r1 \/
            (distance :real^2#real^2->real) (c1,c2) =
            real_abs (real_sub r2 r1))
           ==> c1 = c2 /\ r2 = r1 \/
               (?!x.
                    (distance :real^2#real^2->real) (c1,x) = r2 /\
                    (distance :real^2#real^2->real) (c2,x) = r1)) [2]
  proof
    let r2 r1 be real;
    !c1 c2.
    (real_le (real_of_num 0) r1 /\
    real_le (real_of_num 0) r2 /\
    ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
    (distance :real^2#real^2->real) (c1,c2) = real_abs (real_sub r1 r2))
    ==> c1 = c2 /\ r1 = r2 \/
    (?!x.
        (distance :real^2#real^2->real) (c1,x) = r1 /\
        (distance :real^2#real^2->real) (c2,x) = r2)) =
    (real_le (real_of_num 0) r2 /\
    real_le (real_of_num 0) r1 /\
    ((distance :real^2#real^2->real) (c2,c1) = real_add r2 r1 \/
    (distance :real^2#real^2->real) (c2,c1) = real_abs (real_sub r2 r1))
    ==> c2 = c1 /\ r2 = r1 \/
    (?!x.
        (distance :real^2#real^2->real) (c2,x) = r2 /\
        (distance :real^2#real^2->real) (c1,x) = r1)) [3]
      by MESON_TAC [DIST_SYM; REAL_ADD_SYM; REAL_ABS_SUB];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x y. P x y <=> Q y x) ==> ((!x y. P x y) <=> (!x y. Q x y))"))),3;
  !r1 r2.
      (!c1 c2.
           real_le (real_of_num 0) r1 /\
           real_le (real_of_num 0) r2 /\
           ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
            (distance :real^2#real^2->real) (c1,c2) =
            real_abs (real_sub r1 r2))
           ==> c1 = c2 /\ r1 = r2 \/
               (?!x.
                    (distance :real^2#real^2->real) (c1,x) = r1 /\
                    (distance :real^2#real^2->real) (c2,x) = r2)) =
      (!c1 c2.
           real_le (real_of_num 0) r2 /\
           real_le (real_of_num 0) r1 /\
           ((distance :real^2#real^2->real) (c1,c2) = real_add r2 r1 \/
            (distance :real^2#real^2->real) (c1,c2) =
            real_abs (real_sub r2 r1))
           ==> c1 = c2 /\ r2 = r1 \/
               (?!x.
                    (distance :real^2#real^2->real) (c1,x) = r2 /\
                    (distance :real^2#real^2->real) (c2,x) = r1)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !r1 r2.
      real_le r1 r2
      ==> (!c1 c2.
               real_le (real_of_num 0) r1 /\
               real_le (real_of_num 0) r2 /\
               ((distance :real^2#real^2->real) (c1,c2) =
                real_add r1 r2 \/
                (distance :real^2#real^2->real) (c1,c2) =
                real_abs (real_sub r1 r2))
               ==> c1 = c2 /\ r1 = r2 \/
                   (?!x.
                        (distance :real^2#real^2->real) (c1,x) = r1 /\
                        (distance :real^2#real^2->real) (c2,x) = r2)) [5]
  proof
    let r1 r2 be real;
    real_le r1 r2
    ==> (!c1 c2.
    real_le (real_of_num 0) r1 /\
    real_le (real_of_num 0) r2 /\
    ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
    (distance :real^2#real^2->real) (c1,c2) = real_abs (real_sub r1 r2))
    ==> c1 = c2 /\ r1 = r2 \/
       (?!x.
            (distance :real^2#real^2->real) (c1,x) = r1 /\
            (distance :real^2#real^2->real) (c2,x) = r2)) [6]
    proof
      assume real_le r1 r2 [7];
      !c1 c2.
          real_le (real_of_num 0) r1 /\
          real_le (real_of_num 0) r2 /\
          ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
           (distance :real^2#real^2->real) (c1,c2) =
           real_abs (real_sub r1 r2))
          ==> c1 = c2 /\ r1 = r2 \/
              (?!x.
                   (distance :real^2#real^2->real) (c1,x) = r1 /\
                   (distance :real^2#real^2->real) (c2,x) = r2) [8]
      proof
        let c1 c2 be real^2;
        r1 = (real_of_num 0)
        ==> real_le (real_of_num 0) r1 /\
            real_le (real_of_num 0) r2 /\
            (distance (c1,c2) = real_add r1 r2 \/
             distance (c1,c2) = real_abs (real_sub r1 r2))
        ==> c1 = c2 /\ r1 = r2 \/
            (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [9]
        proof
          assume r1 = (real_of_num 0) [10];
          real_le (real_of_num 0) (real_of_num 0) /\
          real_le (real_of_num 0) r2 /\
          (distance (c1,c2) = real_add (real_of_num 0) r2 \/
           distance (c1,c2) = real_abs (real_sub (real_of_num 0) r2))
          ==> c1 = c2 /\ (real_of_num 0) = r2 \/ distance (c1,c2) = r2 [11]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),7,10;
          real_le (real_of_num 0) (real_of_num 0) /\
          real_le (real_of_num 0) r2 /\
          (distance (c1,c2) = real_add (real_of_num 0) r2 \/
           distance (c1,c2) = real_abs (real_sub (real_of_num 0) r2))
          ==> c1 = c2 /\ (real_of_num 0) = r2 \/ distance (c2,c1) = r2 [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DIST_SYM]),7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [DIST_EQ_0; MESON [] (parse_term "(?!x. a = x /\\ P x) <=> P a")]),7,10,12;
        ~(r1 = (real_of_num 0))
        ==> real_le (real_of_num 0) r1 /\
            real_le (real_of_num 0) r2 /\
            (distance (c1,c2) = real_add r1 r2 \/
             distance (c1,c2) = real_abs (real_sub r1 r2))
        ==> c1 = c2 /\ r1 = r2 \/
            (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [13]
        proof
          assume ~(r1 = (real_of_num 0)) [14];
          r2 = (real_of_num 0)
          ==> real_le (real_of_num 0) r1 /\
              real_le (real_of_num 0) r2 /\
              (distance (c1,c2) = real_add r1 r2 \/
               distance (c1,c2) = real_abs (real_sub r1 r2))
          ==> c1 = c2 /\ r1 = r2 \/
              (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [15]
          proof
            assume r2 = (real_of_num 0) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,16;
          ~(r2 = (real_of_num 0))
          ==> real_le (real_of_num 0) r1 /\
              real_le (real_of_num 0) r2 /\
              (distance (c1,c2) = real_add r1 r2 \/
               distance (c1,c2) = real_abs (real_sub r1 r2))
          ==> c1 = c2 /\ r1 = r2 \/
              (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [17]
          proof
            assume ~(r2 = (real_of_num 0)) [18];
            distance (c1,c2) = real_add r1 r2
            ==> real_lt (real_of_num 0) r2
            ==> real_lt (real_of_num 0) r1
            ==> c1 = c2 /\ r1 = r2 \/
                (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [19]
            proof
              assume distance (c1,c2) = real_add r1 r2 [20];
              assume real_lt (real_of_num 0) r2 [21];
              assume real_lt (real_of_num 0) r1 [22];
              real_le r1 r2
              ==> ~(r1 = (real_of_num 0))
              ==> ~(r2 = (real_of_num 0))
              ==> real_lt (real_of_num 0) r1
              ==> real_lt (real_of_num 0) r2
              ==> distance (c1,c2) = real_add r1 r2
              ==> real_mul (real_div r1 (real_add r1 r2))
                  (real_add r1 r2) =
                  r1 /\
                  real_mul (real_div r2 (real_add r1 r2))
                  (real_add r1 r2) =
                  r2 [23] from CONV_TAC REAL_FIELD;
              real_mul (real_div r1 (real_add r1 r2)) (real_add r1 r2) =
              r1 /\
              real_mul (real_div r2 (real_add r1 r2)) (real_add r1 r2) =
              r2 [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,22,21,20,23;
              real_mul
              (real_div (real_abs r1) (real_abs (real_add r1 r2)))
              (real_add r1 r2) =
              r1 /\
              real_mul
              (real_div (real_abs r2) (real_abs (real_add r1 r2)))
              (real_add r1 r2) =
              r2 [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_LT_IMP_LE; REAL_LT_ADD]),7,14,18,22,21,20,24;
              real_mul (real_abs (real_div r1 (real_add r1 r2)))
              (real_add r1 r2) =
              r1 /\
              real_mul
              (real_abs
              (real_sub (real_div r1 (real_add r1 r2)) (real_of_num 1)))
              (real_add r1 r2) =
              r2 [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NEG;
  REAL_FIELD
    (parse_term
       "&0 < r1 /\\ &0 < r2\n                       ==> r1 / (r1 + r2) - &1 = --r2 / (r1 + r2)")]),7,14,18,22,21,20,25;
              vector_norm
              (real_div r1 (real_add r1 r2) % vector_sub c1 c2) =
              r1 /\
              vector_norm
              (real_sub (real_div r1 (real_add r1 r2)) (real_of_num 1) %
               vector_sub c1 c2) =
              r2 [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist]),7,14,18,22,21,20,26;
              distance
              (c1,
               vector_add c1
               (real_div r1 (real_add r1 r2) % vector_sub c2 c1)) =
              r1 /\
              distance
              (c2,
               vector_add c1
               (real_div r1 (real_add r1 r2) % vector_sub c2 c1)) =
              r2 [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [dist;
  VECTOR_ARITH (parse_term "c1 - (c1 + a % (x - y)):real^2 = a % (y - x)");
  VECTOR_ARITH
    (parse_term "z - (x + a % (z - x)):real^N = (a - &1) % (x - z)")]),7,14,18,22,21,20,27;
              !y.
                  distance (c1,y) = r1 /\ distance (c2,y) = r2
                  ==> y =
                      vector_add c1
                      (real_div r1 (real_add r1 r2) % vector_sub c2 c1) [29]
              proof
                let y be real^2;
                distance (c2,y) = r2
                ==> distance (c1,y) = r1
                ==> y =
                    vector_add c1
                    (real_div r1 (real_add r1 r2) % vector_sub c2 c1) [30]
                proof
                  assume distance (c2,y) = r2 [31];
                  assume distance (c1,y) = r1 [32];
                  real_add r1 r2 = real_add r1 (distance (y,c2)) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIST_SYM]),7,14,18,22,21,20,32,31;
                  (y IN closed_segment [c1,c2]) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM BETWEEN_IN_SEGMENT; between]),7,14,18,22,21,20,32,31,33;
                  !u.
                      real_le (real_of_num 0) u /\
                      real_le u (real_of_num 1) /\
                      y =
                      vector_add (real_sub (real_of_num 1) u % c1)
                      (u % c2)
                      ==> y =
                          vector_add c1
                          (real_div r1 (real_add r1 r2) %
                           vector_sub c2 c1) [35]
                  proof
                    let u be real;
                    real_le u (real_of_num 1)
                    ==> real_le (real_of_num 0) u
                    ==> y =
                        vector_add (real_sub (real_of_num 1) u % c1)
                        (u % c2)
                    ==> y =
                        vector_add c1
                        (real_div r1 (real_add r1 r2) %
                         vector_sub c2 c1) [36]
                    proof
                      assume real_le u (real_of_num 1) [37];
                      assume real_le (real_of_num 0) u [38];
                      real_le u (real_of_num 1)
                      ==> real_le (real_of_num 0) u
                      ==> distance
                          (c2,
                           vector_add (real_sub (real_of_num 1) u % c1)
                           (u % c2)) =
                          r2
                      ==> distance
                          (c1,
                           vector_add (real_sub (real_of_num 1) u % c1)
                           (u % c2)) =
                          r1
                      ==> vector_add (real_sub (real_of_num 1) u % c1)
                          (u % c2) =
                          vector_add c1
                          (real_div r1 (real_add r1 r2) %
                           vector_sub c2 c1) [39]
                      proof
                        assume real_le u (real_of_num 1) [40];
                        assume real_le (real_of_num 0) u [41];
                        assume distance
                               (c2,
                                vector_add
                                (real_sub (real_of_num 1) u % c1)
                                (u % c2)) =
                               r2 [42];
                        assume distance
                               (c1,
                                vector_add
                                (real_sub (real_of_num 1) u % c1)
                                (u % c2)) =
                               r1 [43];
                        real_mul u (real_add r1 r2) = r1
                        ==> vector_add c1 (u % vector_sub c2 c1) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [44]
                        proof
                          assume real_mul u (real_add r1 r2) = r1 [45];
                          real_le r1 r2
                          ==> ~(r1 = (real_of_num 0))
                          ==> ~(r2 = (real_of_num 0))
                          ==> real_lt (real_of_num 0) r1
                          ==> real_lt (real_of_num 0) r2
                          ==> distance (c1,c2) = real_add r1 r2
                          ==> distance
                              (c2,
                               vector_add
                               (real_sub (real_of_num 1) u % c1)
                               (u % c2)) =
                              r2
                          ==> real_le (real_of_num 0) u
                          ==> real_le u (real_of_num 1)
                          ==> real_mul u (real_add r1 r2) = r1
                          ==> u = real_div r1 (real_add r1 r2) [46]
                            from CONV_TAC REAL_FIELD;
                          u = real_div r1 (real_add r1 r2) [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,22,21,20,42,41,40,45,46;
                          ((%) :real->real^2->real^2) u =
                          ((%) :real->real^2->real^2)
                          (real_div r1 (real_add r1 r2)) [48]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,14,18,22,21,20,42,41,40,45,47;
                          u % vector_sub c2 c1 =
                          real_div r1 (real_add r1 r2) %
                          vector_sub c2 c1 [49]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),7,14,18,22,21,20,42,41,40,45,48;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,14,18,22,21,20,42,41,40,45,49;
                        vector_norm (u % vector_sub c1 c2) = r1
                        ==> vector_add c1 (u % vector_sub c2 c1) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist; real_abs]),7,14,18,22,21,20,42,41,40,44;
                        vector_norm (vector_neg (u % vector_sub c2 c1)) =
                        r1
                        ==> vector_add c1 (u % vector_sub c2 c1) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "--(a % (x - y)):real^N = a % (y - x)")]),7,14,18,22,21,20,42,41,40,50;
                        vector_norm (u % vector_sub c2 c1) = r1
                        ==> vector_add c1 (u % vector_sub c2 c1) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NORM_NEG]),7,14,18,22,21,20,42,41,40,51;
                        distance
                        (c1,vector_add c1 (u % vector_sub c2 c1)) =
                        r1
                        ==> vector_add c1 (u % vector_sub c2 c1) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(x:real^2,x + y) = norm y")]),7,14,18,22,21,20,42,41,40,52;
                        distance
                        (c1,
                         vector_add (real_sub (real_of_num 1) u % c1)
                         (u % c2)) =
                        r1
                        ==> vector_add
                            (real_sub (real_of_num 1) u % c1)
                            (u % c2) =
                            vector_add c1
                            (real_div r1 (real_add r1 r2) %
                             vector_sub c2 c1) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term "(&1 - u) % c1 + u % c2:real^N = c1 + u % (c2 - c1)")]),7,14,18,22,21,20,42,41,40,53;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "dist(c1:real^2,(&1 - u) % c1 + u % c2) = r1")),7,14,18,22,21,20,43,42,41,40,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),7,14,18,22,21,20,32,31,38,37,39;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),7,14,18,22,21,20,32,31,36;
                  (?u.
                       real_le (real_of_num 0) u /\
                       real_le u (real_of_num 1) /\
                       y =
                       vector_add (real_sub (real_of_num 1) u % c1)
                       (u % c2))
                  ==> y =
                      vector_add c1
                      (real_div r1 (real_add r1 r2) % vector_sub c2 c1) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real") MP_TAC)),7,14,18,22,21,20,32,31,35;
                  y IN closed_segment [c1,c2]
                  ==> y =
                      vector_add c1
                      (real_div r1 (real_add r1 r2) % vector_sub c2 c1) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT]),7,14,18,22,21,20,32,31,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(y:real^2) IN segment[c1,c2]") MP_TAC),7,14,18,22,21,20,32,31,34,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,14,18,22,21,20,30;
              (distance
               (c1,
                vector_add c1
                (real_div r1 (real_add r1 r2) % vector_sub c2 c1)) =
               r1 /\
               distance
               (c2,
                vector_add c1
                (real_div r1 (real_add r1 r2) % vector_sub c2 c1)) =
               r2) /\
              (!y.
                   distance (c1,y) = r1 /\ distance (c2,y) = r2
                   ==> y =
                       vector_add c1
                       (real_div r1 (real_add r1 r2) %
                        vector_sub c2 c1)) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,14,18,22,21,20,28,29;
              ?x.
                  (distance (c1,x) = r1 /\ distance (c2,x) = r2) /\
                  (!y.
                       distance (c1,y) = r1 /\ distance (c2,y) = r2
                       ==> y = x) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c1 + r1 / (r1 + r2) % (c2 - c1):real^2")),7,14,18,22,21,20,57;
              ?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2 [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),7,14,18,22,21,20,58;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,14,18,22,21,20,59;
            distance (c1,c2) = real_sub r2 r1
            ==> real_lt (real_of_num 0) r2
            ==> real_lt (real_of_num 0) r1
            ==> c1 = c2 /\ r1 = r2 \/
                (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [60]
            proof
              assume distance (c1,c2) = real_sub r2 r1 [61];
              assume real_lt (real_of_num 0) r2 [62];
              assume real_lt (real_of_num 0) r1 [63];
              r1 = r2
              ==> c1 = c2 /\ r1 = r2 \/
                  (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [64]
              proof
                assume r1 = r2 [65];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SUB_REFL; DIST_EQ_0]),7,14,18,63,62,61,65;
              ~(r1 = r2)
              ==> c1 = c2 /\ r1 = r2 \/
                  (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [66]
              proof
                assume ~(r1 = r2) [67];
                real_lt r1 r2 [68]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,18,63,62,61,67;
                real_lt r1 r2
                ==> (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [69]
                proof
                  assume real_lt r1 r2 [70];
                  real_le r1 r2
                  ==> ~(r1 = (real_of_num 0))
                  ==> ~(r2 = (real_of_num 0))
                  ==> real_lt (real_of_num 0) r1
                  ==> real_lt (real_of_num 0) r2
                  ==> distance (c1,c2) = real_sub r2 r1
                  ==> ~(r1 = r2)
                  ==> real_lt r1 r2
                  ==> real_mul (real_div r1 (real_sub r2 r1))
                      (real_sub r2 r1) =
                      r1 /\
                      real_mul (real_div r2 (real_sub r2 r1))
                      (real_sub r2 r1) =
                      r2 [71] from CONV_TAC REAL_FIELD;
                  real_mul (real_div r1 (real_sub r2 r1))
                  (real_sub r2 r1) =
                  r1 /\
                  real_mul (real_div r2 (real_sub r2 r1))
                  (real_sub r2 r1) =
                  r2 [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,63,62,61,67,70,71;
                  real_mul
                  (real_div (real_abs r1) (real_abs (real_sub r2 r1)))
                  (real_sub r2 r1) =
                  r1 /\
                  real_mul
                  (real_div (real_abs r2) (real_abs (real_sub r2 r1)))
                  (real_sub r2 r1) =
                  r2 [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_SUB_LE; REAL_LT_IMP_LE]),7,14,18,63,62,61,67,70,72;
                  real_mul
                  (real_abs
                  (real_sub (real_of_num 1)
                  (real_div r2 (real_sub r2 r1))))
                  (real_sub r2 r1) =
                  r1 /\
                  real_mul (real_abs (real_div r2 (real_sub r2 r1)))
                  (real_sub r2 r1) =
                  r2 [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NEG;
  REAL_FIELD
    (parse_term "r1 < r2 ==> &1 - r2 / (r2 - r1) = --(r1 / (r2 - r1))")]),7,14,18,63,62,61,67,70,73;
                  vector_norm
                  (real_sub (real_of_num 1)
                   (real_div r2 (real_sub r2 r1)) %
                   vector_sub c1 c2) =
                  r1 /\
                  vector_norm
                  (vector_neg
                  (real_div r2 (real_sub r2 r1) % vector_sub c1 c2)) =
                  r2 [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; NORM_NEG; GSYM dist]),7,14,18,63,62,61,67,70,74;
                  distance
                  (c1,
                   vector_add c2
                   (real_div r2 (real_sub r2 r1) % vector_sub c1 c2)) =
                  r1 /\
                  distance
                  (c2,
                   vector_add c2
                   (real_div r2 (real_sub r2 r1) % vector_sub c1 c2)) =
                  r2 [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [dist;
  VECTOR_ARITH
    (parse_term
       "c1 - (c1 + a % (x - y)):real^2 = --(a % (x - y)) /\\\n             c1 - (c2 + a % (c1 - c2)):real^2 = (&1 - a) % (c1 - c2)")]),7,14,18,63,62,61,67,70,75;
                  !y.
                      distance (c1,y) = r1 /\ distance (c2,y) = r2
                      ==> y =
                          vector_add c2
                          (real_div r2 (real_sub r2 r1) %
                           vector_sub c1 c2) [77]
                  proof
                    let y be real^2;
                    distance (c2,y) = r2
                    ==> distance (c1,y) = r1
                    ==> y =
                        vector_add c2
                        (real_div r2 (real_sub r2 r1) %
                         vector_sub c1 c2) [78]
                    proof
                      assume distance (c2,y) = r2 [79];
                      assume distance (c1,y) = r1 [80];
                      r2 = real_add (distance (c1,c2)) r1 [81]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),7,14,18,63,62,61,67,70,80,79;
                      r2 = real_add (distance (c2,c1)) r1 [82]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [DIST_SYM]),7,14,18,63,62,61,67,70,80,79,81;
                      (c1 IN closed_segment [c2,y]) [83]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM BETWEEN_IN_SEGMENT; between]),7,14,18,63,62,61,67,70,80,79,82;
                      !u.
                          real_le (real_of_num 0) u /\
                          real_le u (real_of_num 1) /\
                          c1 =
                          vector_add (real_sub (real_of_num 1) u % c2)
                          (u % y)
                          ==> y =
                              vector_add c2
                              (real_div r2 (real_sub r2 r1) %
                               vector_sub c1 c2) [84]
                      proof
                        let u be real;
                        real_le u (real_of_num 1)
                        ==> real_le (real_of_num 0) u
                        ==> c1 =
                            vector_add
                            (real_sub (real_of_num 1) u % c2)
                            (u % y)
                        ==> y =
                            vector_add c2
                            (real_div r2 (real_sub r2 r1) %
                             vector_sub c1 c2) [85]
                        proof
                          assume real_le u (real_of_num 1) [86];
                          assume real_le (real_of_num 0) u [87];
                          u = (real_of_num 0)
                          ==> c1 =
                              vector_add
                              (real_sub (real_of_num 1) u % c2)
                              (u % y)
                          ==> y =
                              vector_add c2
                              (real_div r2 (real_sub r2 r1) %
                               vector_sub c1 c2) [88]
                          proof
                            assume u = (real_of_num 0) [89];
                            c1 = c2
                            ==> y =
                                vector_add c2
                                (real_div r2 (real_sub r2 r1) %
                                 vector_sub c1 c2) [90]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIST_EQ_0; REAL_SUB_0]),7,14,18,63,62,61,67,70,80,79,87,86,89;
                            c1 = (real_of_num 1) % c2
                            ==> y =
                                vector_add c2
                                (real_div r2 (real_sub r2 r1) %
                                 vector_sub c1 c2) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VECTOR_MUL_LID]),7,14,18,63,62,61,67,70,80,79,87,86,89,90;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VECTOR_MUL_LZERO; VECTOR_ADD_RID; REAL_SUB_RZERO]),7,14,18,63,62,61,67,70,80,79,87,86,89,91;
                          ~(u = (real_of_num 0))
                          ==> c1 =
                              vector_add
                              (real_sub (real_of_num 1) u % c2)
                              (u % y)
                          ==> y =
                              vector_add c2
                              (real_div r2 (real_sub r2 r1) %
                               vector_sub c1 c2) [92]
                          proof
                            assume ~(u = (real_of_num 0)) [93];
                            ~(u = (real_of_num 0))
                            ==> real_le u (real_of_num 1)
                            ==> real_le (real_of_num 0) u
                            ==> distance (c2,y) = r2
                            ==> distance
                                (vector_add
                                 (real_sub (real_of_num 1) u % c2)
                                 (u % y),
                                 y) =
                                r1
                            ==> real_lt r1 r2
                            ==> ~(r1 = r2)
                            ==> distance
                                (vector_add
                                 (real_sub (real_of_num 1) u % c2)
                                 (u % y),
                                 c2) =
                                real_sub r2 r1
                            ==> y =
                                vector_add c2
                                (real_div r2 (real_sub r2 r1) %
                                 vector_sub
                                 (vector_add
                                  (real_sub (real_of_num 1) u % c2)
                                 (u % y))
                                 c2) [94]
                            proof
                              assume ~(u = (real_of_num 0)) [95];
                              assume real_le u (real_of_num 1) [96];
                              assume real_le (real_of_num 0) u [97];
                              assume distance (c2,y) = r2 [98];
                              assume distance
                                     (vector_add
                                      (real_sub (real_of_num 1) u % c2)
                                      (u % y),
                                      y) =
                                     r1 [99];
                              assume real_lt r1 r2 [100];
                              assume ~(r1 = r2) [101];
                              assume distance
                                     (vector_add
                                      (real_sub (real_of_num 1) u % c2)
                                      (u % y),
                                      c2) =
                                     real_sub r2 r1 [102];
                              real_le r1 r2
                              ==> ~(r1 = (real_of_num 0))
                              ==> ~(r2 = (real_of_num 0))
                              ==> real_lt (real_of_num 0) r1
                              ==> real_lt (real_of_num 0) r2
                              ==> ~(r1 = r2)
                              ==> real_lt r1 r2
                              ==> distance
                                  (vector_add
                                   (real_sub (real_of_num 1) u % c2)
                                   (u % y),
                                   y) =
                                  r1
                              ==> distance (c2,y) = r2
                              ==> real_le (real_of_num 0) u
                              ==> real_le u (real_of_num 1)
                              ==> ~(u = (real_of_num 0))
                              ==> real_sub (real_of_num 1)
                                  (real_mul
                                   (real_div r2 (real_mul u r2))
                                  u) =
                                  (real_of_num 0) [103]
                                from CONV_TAC REAL_FIELD;
                              real_sub (real_of_num 1)
                              (real_mul (real_div r2 (real_mul u r2))
                              u) =
                              (real_of_num 0) [104]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,14,18,63,62,101,100,99,98,97,96,95,103;
                              real_sub (real_of_num 1)
                              (real_mul (real_div r2 (real_mul u r2))
                              u) =
                              (real_of_num 0) \/
                              vector_sub y c2 = vec 0 [105]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),7,14,18,63,62,101,100,99,98,97,96,95,104;
                              y =
                              vector_add c2
                              (real_div r2 (real_mul u r2) %
                               u %
                               vector_sub y c2) [106]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_MUL_EQ_0;
  VECTOR_ARITH
    (parse_term
       "y:real^2 = c + u % v % (y - c) <=>\n        (&1 - u * v) % (y - c) = vec 0")]),7,14,18,63,62,101,100,99,98,97,96,95,105;
                              real_mul u r2 = real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   u %
                                   vector_sub y c2) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),7,14,18,63,62,101,100,99,98,97,96,95,106;
                              real_mul u r2 = real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add c2
                                   (u % vector_sub y c2))
                                   c2) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH
     (parse_term
        "c + v % ((c + u % (y - c)) - c):real^2 = c + v % u % (y - c)")]),7,14,18,63,62,101,100,99,98,97,96,95,107;
                              vector_norm (u % vector_sub c2 y) =
                              real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add c2
                                   (u % vector_sub y c2))
                                   c2) [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_MUL; GSYM dist; real_abs]),7,14,18,63,62,101,100,99,98,97,96,95,108;
                              vector_norm
                              (vector_neg (u % vector_sub y c2)) =
                              real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add c2
                                   (u % vector_sub y c2))
                                   c2) [110]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ARITH (parse_term "--(a % (x - y)):real^N = a % (y - x)")]),7,14,18,63,62,101,100,99,98,97,96,95,109;
                              vector_norm (u % vector_sub y c2) =
                              real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add c2
                                   (u % vector_sub y c2))
                                   c2) [111]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM NORM_NEG]),7,14,18,63,62,101,100,99,98,97,96,95,110;
                              distance
                              (vector_add c2 (u % vector_sub y c2),c2) =
                              real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add c2
                                   (u % vector_sub y c2))
                                   c2) [112]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(x + y:real^2,x) = norm y")]),7,14,18,63,62,101,100,99,98,97,96,95,111;
                              distance
                              (vector_add
                               (real_sub (real_of_num 1) u % c2)
                               (u % y),
                               c2) =
                              real_sub r2 r1
                              ==> y =
                                  vector_add c2
                                  (real_div r2 (real_sub r2 r1) %
                                   vector_sub
                                   (vector_add
                                    (real_sub (real_of_num 1) u % c2)
                                   (u % y))
                                   c2) [113]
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
                      (?u.
                           real_le (real_of_num 0) u /\
                           real_le u (real_of_num 1) /\
                           c1 =
                           vector_add (real_sub (real_of_num 1) u % c2)
                           (u % y))
                      ==> y =
                          vector_add c2
                          (real_div r2 (real_sub r2 r1) %
                           vector_sub c1 c2) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "u:real") MP_TAC)),7,14,18,63,62,61,67,70,80,79,84;
                      c1 IN closed_segment [c2,y]
                      ==> y =
                          vector_add c2
                          (real_div r2 (real_sub r2 r1) %
                           vector_sub c1 c2) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT]),7,14,18,63,62,61,67,70,80,79,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(c1:real^2) IN segment[c2,y]") MP_TAC),7,14,18,63,62,61,67,70,80,79,83,115;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),7,14,18,63,62,61,67,70,78;
                  (distance
                   (c1,
                    vector_add c2
                    (real_div r2 (real_sub r2 r1) % vector_sub c1 c2)) =
                   r1 /\
                   distance
                   (c2,
                    vector_add c2
                    (real_div r2 (real_sub r2 r1) % vector_sub c1 c2)) =
                   r2) /\
                  (!y.
                       distance (c1,y) = r1 /\ distance (c2,y) = r2
                       ==> y =
                           vector_add c2
                           (real_div r2 (real_sub r2 r1) %
                            vector_sub c1 c2)) [116]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,14,18,63,62,61,67,70,76,77;
                  ?x.
                      (distance (c1,x) = r1 /\ distance (c2,x) = r2) /\
                      (!y.
                           distance (c1,y) = r1 /\ distance (c2,y) = r2
                           ==> y = x) [117]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c2 + r2 / (r2 - r1) % (c1 - c2):real^2")),7,14,18,63,62,61,67,70,116;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),7,14,18,63,62,61,67,70,117;
                ?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2 [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "r1 < r2") ASSUME_TAC),7,14,18,63,62,61,67,68,69;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),7,14,18,63,62,61,67,118;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "r1:real = r2")),7,14,18,63,62,61,64,66;
            real_lt (real_of_num 0) r1 /\
            real_lt (real_of_num 0) r2 /\
            (distance (c1,c2) = real_add r1 r2 \/
             distance (c1,c2) = real_sub r2 r1)
            ==> c1 = c2 /\ r1 = r2 \/
                (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [119]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),7,14,18,19,60;
            real_le (real_of_num 0) r1 /\
            real_le (real_of_num 0) r2 /\
            (distance (c1,c2) = real_add r1 r2 \/
             distance (c1,c2) = real_sub r2 r1)
            ==> c1 = c2 /\ r1 = r2 \/
                (?!x. distance (c1,x) = r1 /\ distance (c2,x) = r2) [120]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LE_LT]),7,14,18,119;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "r1 <= r2 ==> abs(r1 - r2) = r2 - r1")]),7,14,18,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "r2 = &0")),7,14,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "r1 = &0")),7,9,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  (!r1 r2.
       (!c1 c2.
            real_le (real_of_num 0) r1 /\
            real_le (real_of_num 0) r2 /\
            ((distance :real^2#real^2->real) (c1,c2) = real_add r1 r2 \/
             (distance :real^2#real^2->real) (c1,c2) =
             real_abs (real_sub r1 r2))
            ==> c1 = c2 /\ r1 = r2 \/
                (?!x.
                     (distance :real^2#real^2->real) (c1,x) = r1 /\
                     (distance :real^2#real^2->real) (c2,x) = r2)) =
       (!c1 c2.
            real_le (real_of_num 0) r2 /\
            real_le (real_of_num 0) r1 /\
            ((distance :real^2#real^2->real) (c1,c2) = real_add r2 r1 \/
             (distance :real^2#real^2->real) (c1,c2) =
             real_abs (real_sub r2 r1))
            ==> c1 = c2 /\ r2 = r1 \/
                (?!x.
                     (distance :real^2#real^2->real) (c1,x) = r2 /\
                     (distance :real^2#real^2->real) (c2,x) = r1))) /\
  (!r1 r2.
       real_le r1 r2
       ==> (!c1 c2.
                real_le (real_of_num 0) r1 /\
                real_le (real_of_num 0) r2 /\
                ((distance :real^2#real^2->real) (c1,c2) =
                 real_add r1 r2 \/
                 (distance :real^2#real^2->real) (c1,c2) =
                 real_abs (real_sub r1 r2))
                ==> c1 = c2 /\ r1 = r2 \/
                    (?!x.
                         (distance :real^2#real^2->real) (c1,x) = r1 /\
                         (distance :real^2#real^2->real) (c2,x) = r2))) [121]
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

let FEUERBACH = Miz3_inline.prove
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
  ("@binding:100/feuerbach.ml:111:4:FEUERBACH:0", {miz|!(a :real^2) b c mbc mac mab pbc pac pab ncenter icenter nradius iradius.
    ~collinear {(a :real^2), b, c} /\
    midpoint ((a :real^2),b) = mab /\
    midpoint (b,c) = mbc /\
    midpoint (c,(a :real^2)) = mac /\
    distance (ncenter,mbc) = nradius /\
    distance (ncenter,mac) = nradius /\
    distance (ncenter,mab) = nradius /\
    distance (icenter,pbc) = iradius /\
    distance (icenter,pac) = iradius /\
    distance (icenter,pab) = iradius /\
    collinear {(a :real^2), b, pab} /\
    orthogonal (vector_sub (a :real^2) b) (vector_sub icenter pab) /\
    collinear {b, c, pbc} /\
    orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
    collinear {(a :real^2), c, pac} /\
    orthogonal (vector_sub (a :real^2) c) (vector_sub icenter pac)
    ==> ncenter = icenter /\ nradius = iradius \/
        (?!x.
             distance (ncenter,x) = nradius /\
             distance (icenter,x) = iradius) [1]
proof
  !mbc mac mab pab b pbc (a :real^2) c pac ncenter icenter nradius iradius.
      ~collinear {(a :real^2), b, c} /\
      midpoint ((a :real^2),b) = mab /\
      midpoint (b,c) = mbc /\
      midpoint (c,(a :real^2)) = mac /\
      distance (ncenter,mbc) = nradius /\
      distance (ncenter,mac) = nradius /\
      distance (ncenter,mab) = nradius /\
      distance (icenter,pbc) = iradius /\
      distance (icenter,pac) = iradius /\
      distance (icenter,pab) = iradius /\
      collinear {(a :real^2), b, pab} /\
      orthogonal (vector_sub (a :real^2) b) (vector_sub icenter pab) /\
      collinear {b, c, pbc} /\
      orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
      collinear {(a :real^2), c, pac} /\
      orthogonal (vector_sub (a :real^2) c) (vector_sub icenter pac)
      ==> ncenter = icenter /\ nradius = iradius \/
          (?!x.
               distance (ncenter,x) = nradius /\
               distance (icenter,x) = iradius) [2]
  proof
    let mbc mac mab pab b pbc a c pac ncenter icenter be real^2;
    let nradius iradius be real;
    ~collinear {a, b, c} /\
    midpoint (a,b) = mab /\
    midpoint (b,c) = mbc /\
    midpoint (c,a) = mac /\
    distance (ncenter,mbc) = nradius /\
    distance (ncenter,mac) = nradius /\
    distance (ncenter,mab) = nradius /\
    distance (icenter,pbc) = iradius /\
    distance (icenter,pac) = iradius /\
    distance (icenter,pab) = iradius /\
    collinear {a, b, pab} /\
    orthogonal (vector_sub a b) (vector_sub icenter pab) /\
    collinear {b, c, pbc} /\
    orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
    collinear {a, c, pac} /\
    orthogonal (vector_sub a c) (vector_sub icenter pac)
    ==> ncenter = icenter /\ nradius = iradius \/
    (?!x. distance (ncenter,x) = nradius /\ distance (icenter,x) = iradius) [3]
    proof
      assume ~collinear {a, b, c} /\
             midpoint (a,b) = mab /\
             midpoint (b,c) = mbc /\
             midpoint (c,a) = mac /\
             distance (ncenter,mbc) = nradius /\
             distance (ncenter,mac) = nradius /\
             distance (ncenter,mab) = nradius /\
             distance (icenter,pbc) = iradius /\
             distance (icenter,pac) = iradius /\
             distance (icenter,pab) = iradius /\
             collinear {a, b, pab} /\
             orthogonal (vector_sub a b) (vector_sub icenter pab) /\
             collinear {b, c, pbc} /\
             orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
             collinear {a, c, pac} /\
             orthogonal (vector_sub a c) (vector_sub icenter pac) [4];
      real_le (real_of_num 0) iradius
      ==> real_le (real_of_num 0) nradius
      ==> ~collinear {a, b, c} /\
          midpoint (a,b) = mab /\
          midpoint (b,c) = mbc /\
          midpoint (c,a) = mac /\
          distance (ncenter,mbc) = nradius /\
          distance (ncenter,mac) = nradius /\
          distance (ncenter,mab) = nradius /\
          distance (icenter,pbc) = iradius /\
          distance (icenter,pac) = iradius /\
          distance (icenter,pab) = iradius /\
          collinear {a, b, pab} /\
          orthogonal (vector_sub a b) (vector_sub icenter pab) /\
          collinear {b, c, pbc} /\
          orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
          collinear {a, c, pac} /\
          orthogonal (vector_sub a c) (vector_sub icenter pac)
      ==> real_le (real_of_num 0) nradius /\
          real_le (real_of_num 0) iradius /\
          (distance (ncenter,icenter) = real_add nradius iradius \/
           distance (ncenter,icenter) =
           real_abs (real_sub nradius iradius)) [5]
      proof
        assume real_le (real_of_num 0) iradius [6];
        assume real_le (real_of_num 0) nradius [7];
        !mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
            midpoint (vec 0,vec 0) = mab /\
            midpoint (vec 0,(c :real^2)) = mbc /\
            midpoint ((c :real^2),vec 0) = mac /\
            ~collinear {vec 0, vec 0, (c :real^2)} /\
            real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
            real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
            real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
            real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
            real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
            real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
            collinear {vec 0, vec 0, pab} /\
            orthogonal (vector_sub (vec 0) (vec 0))
            (vector_sub icenter pab) /\
            collinear {vec 0, (c :real^2), pbc} /\
            orthogonal (vector_sub (vec 0) (c :real^2))
            (vector_sub icenter pbc) /\
            collinear {vec 0, (c :real^2), pac} /\
            orthogonal (vector_sub (vec 0) (c :real^2))
            (vector_sub icenter pac)
            ==> real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_add nradius iradius) 2 \/
                real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_sub nradius iradius) 2 [8]
          from REWRITE_TAC [INSERT_AC; COLLINEAR_2];
        !b.
            real_le (real_of_num 0) b
            ==> real_mul b (real_of_num 1) = (real_of_num 1)
            ==> (!mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
                     midpoint (vec 0,b % basis 1) = mab /\
                     midpoint (b % basis 1,(c :real^2)) = mbc /\
                     midpoint ((c :real^2),vec 0) = mac /\
                     ~collinear {vec 0, b % basis 1, (c :real^2)} /\
                     real_pow (distance (ncenter,mbc)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mac)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mab)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (icenter,pbc)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pac)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pab)) 2 =
                     real_pow iradius 2 /\
                     collinear {vec 0, b % basis 1, pab} /\
                     orthogonal (vector_sub (vec 0) (b % basis 1))
                     (vector_sub icenter pab) /\
                     collinear {b % basis 1, (c :real^2), pbc} /\
                     orthogonal (vector_sub (b % basis 1) (c :real^2))
                     (vector_sub icenter pbc) /\
                     collinear {vec 0, (c :real^2), pac} /\
                     orthogonal (vector_sub (vec 0) (c :real^2))
                     (vector_sub icenter pac)
                     ==> real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_add nradius iradius) 2 \/
                         real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_sub nradius iradius) 2) [9]
        proof
          let b be real;
          !mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
              midpoint (vec 0,basis 1) = mab /\
              midpoint (basis 1,(c :real^2)) = mbc /\
              midpoint ((c :real^2),vec 0) = mac /\
              ~collinear {vec 0, basis 1, (c :real^2)} /\
              real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
              real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
              collinear {vec 0, basis 1, pab} /\
              orthogonal (vector_sub (vec 0) (basis 1))
              (vector_sub icenter pab) /\
              collinear {basis 1, (c :real^2), pbc} /\
              orthogonal (vector_sub (basis 1) (c :real^2))
              (vector_sub icenter pbc) /\
              collinear {vec 0, (c :real^2), pac} /\
              orthogonal (vector_sub (vec 0) (c :real^2))
              (vector_sub icenter pac)
              ==> real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_add nradius iradius) 2 \/
                  real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_sub nradius iradius) 2 [10]
          proof
            let mbc mac mab pab pbc c pac ncenter icenter be real^2;
            let nradius iradius be real;
            mac = midpoint (c,vec 0)
            ==> mbc = midpoint (basis 1,c)
            ==> mab = midpoint (vec 0,basis 1)
            ==> ~collinear {vec 0, basis 1, c} /\
                real_pow (distance (ncenter,mbc)) 2 =
                real_pow nradius 2 /\
                real_pow (distance (ncenter,mac)) 2 =
                real_pow nradius 2 /\
                real_pow (distance (ncenter,mab)) 2 =
                real_pow nradius 2 /\
                real_pow (distance (icenter,pbc)) 2 =
                real_pow iradius 2 /\
                real_pow (distance (icenter,pac)) 2 =
                real_pow iradius 2 /\
                real_pow (distance (icenter,pab)) 2 =
                real_pow iradius 2 /\
                collinear {vec 0, basis 1, pab} /\
                orthogonal (vector_sub (vec 0) (basis 1))
                (vector_sub icenter pab) /\
                collinear {basis 1, c, pbc} /\
                orthogonal (vector_sub (basis 1) c)
                (vector_sub icenter pbc) /\
                collinear {vec 0, c, pac} /\
                orthogonal (vector_sub (vec 0) c)
                (vector_sub icenter pac)
            ==> real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_add nradius iradius) 2 \/
                real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_sub nradius iradius) 2 [11]
            proof
              assume mac = midpoint (c,vec 0) [12];
              assume mbc = midpoint (basis 1,c) [13];
              assume mab = midpoint (vec 0,basis 1) [14];
              ~(real_mul (real_sub (c$1) (real_of_num 0))
                (real_sub (real_of_num 0) (real_of_num 0)) =
                real_mul (real_sub (real_of_num 1) (real_of_num 0))
                (real_sub (c$2) (real_of_num 0))) /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 1) (c$1))))
              (real_mul (ncenter$2)
              (real_mul (real_inv (real_of_num 2))
              (real_add (real_of_num 0) (c$2))))))
              (real_sub
               (real_add
                (real_mul
                 (real_mul (real_inv (real_of_num 2))
                 (real_add (real_of_num 1) (c$1)))
                (ncenter$1))
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (real_of_num 0) (c$2)))
               (ncenter$2)))
              (real_add
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (real_of_num 1) (c$1)))
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 1) (c$1))))
              (real_mul
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 0) (c$2)))
              (real_mul (real_inv (real_of_num 2))
              (real_add (real_of_num 0) (c$2)))))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               (real_mul (real_inv (real_of_num 2))
               (real_add (c$1) (real_of_num 0))))
              (real_mul (ncenter$2)
              (real_mul (real_inv (real_of_num 2))
              (real_add (c$2) (real_of_num 0))))))
              (real_sub
               (real_add
                (real_mul
                 (real_mul (real_inv (real_of_num 2))
                 (real_add (c$1) (real_of_num 0)))
                (ncenter$1))
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (c$2) (real_of_num 0)))
               (ncenter$2)))
              (real_add
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (c$1) (real_of_num 0)))
               (real_mul (real_inv (real_of_num 2))
               (real_add (c$1) (real_of_num 0))))
              (real_mul
               (real_mul (real_inv (real_of_num 2))
               (real_add (c$2) (real_of_num 0)))
              (real_mul (real_inv (real_of_num 2))
              (real_add (c$2) (real_of_num 0)))))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 0) (real_of_num 1))))
              (real_mul (ncenter$2)
              (real_mul (real_inv (real_of_num 2))
              (real_add (real_of_num 0) (real_of_num 0))))))
              (real_sub
               (real_add
                (real_mul
                 (real_mul (real_inv (real_of_num 2))
                 (real_add (real_of_num 0) (real_of_num 1)))
                (ncenter$1))
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (real_of_num 0) (real_of_num 0)))
               (ncenter$2)))
              (real_add
               (real_mul
                (real_mul (real_inv (real_of_num 2))
                (real_add (real_of_num 0) (real_of_num 1)))
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 0) (real_of_num 1))))
              (real_mul
               (real_mul (real_inv (real_of_num 2))
               (real_add (real_of_num 0) (real_of_num 0)))
              (real_mul (real_inv (real_of_num 2))
              (real_add (real_of_num 0) (real_of_num 0)))))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pbc$1))
              (real_mul (icenter$2) (pbc$2))))
              (real_sub
               (real_add (real_mul (pbc$1) (icenter$1))
               (real_mul (pbc$2) (icenter$2)))
              (real_add (real_mul (pbc$1) (pbc$1))
              (real_mul (pbc$2) (pbc$2)))) =
              real_pow iradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pac$1))
              (real_mul (icenter$2) (pac$2))))
              (real_sub
               (real_add (real_mul (pac$1) (icenter$1))
               (real_mul (pac$2) (icenter$2)))
              (real_add (real_mul (pac$1) (pac$1))
              (real_mul (pac$2) (pac$2)))) =
              real_pow iradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pab$1))
              (real_mul (icenter$2) (pab$2))))
              (real_sub
               (real_add (real_mul (pab$1) (icenter$1))
               (real_mul (pab$2) (icenter$2)))
              (real_add (real_mul (pab$1) (pab$1))
              (real_mul (pab$2) (pab$2)))) =
              real_pow iradius 2 /\
              real_mul (real_sub (pab$1) (real_of_num 0))
              (real_sub (real_of_num 0) (real_of_num 0)) =
              real_mul (real_sub (real_of_num 1) (real_of_num 0))
              (real_sub (pab$2) (real_of_num 0)) /\
              real_sub
              (real_sub
               (real_add (real_mul (real_of_num 0) (icenter$1))
               (real_mul (real_of_num 0) (icenter$2)))
              (real_add (real_mul (real_of_num 0) (pab$1))
              (real_mul (real_of_num 0) (pab$2))))
              (real_sub
               (real_add (real_mul (real_of_num 1) (icenter$1))
               (real_mul (real_of_num 0) (icenter$2)))
              (real_add (real_mul (real_of_num 1) (pab$1))
              (real_mul (real_of_num 0) (pab$2)))) =
              (real_of_num 0) /\
              real_mul (real_sub (pbc$1) (real_of_num 1))
              (real_sub (c$2) (real_of_num 0)) =
              real_mul (real_sub (c$1) (real_of_num 1))
              (real_sub (pbc$2) (real_of_num 0)) /\
              real_sub
              (real_sub
               (real_add (real_mul (real_of_num 1) (icenter$1))
               (real_mul (real_of_num 0) (icenter$2)))
              (real_add (real_mul (real_of_num 1) (pbc$1))
              (real_mul (real_of_num 0) (pbc$2))))
              (real_sub
               (real_add (real_mul (c$1) (icenter$1))
               (real_mul (c$2) (icenter$2)))
              (real_add (real_mul (c$1) (pbc$1))
              (real_mul (c$2) (pbc$2)))) =
              (real_of_num 0) /\
              real_mul (real_sub (pac$1) (real_of_num 0))
              (real_sub (c$2) (real_of_num 0)) =
              real_mul (real_sub (c$1) (real_of_num 0))
              (real_sub (pac$2) (real_of_num 0)) /\
              real_sub
              (real_sub
               (real_add (real_mul (real_of_num 0) (icenter$1))
               (real_mul (real_of_num 0) (icenter$2)))
              (real_add (real_mul (real_of_num 0) (pac$1))
              (real_mul (real_of_num 0) (pac$2))))
              (real_sub
               (real_add (real_mul (c$1) (icenter$1))
               (real_mul (c$2) (icenter$2)))
              (real_add (real_mul (c$1) (pac$1))
              (real_mul (c$2) (pac$2)))) =
              (real_of_num 0)
              ==> real_sub
                  (real_sub
                   (real_add (real_mul (ncenter$1) (ncenter$1))
                   (real_mul (ncenter$2) (ncenter$2)))
                  (real_add (real_mul (ncenter$1) (icenter$1))
                  (real_mul (ncenter$2) (icenter$2))))
                  (real_sub
                   (real_add (real_mul (icenter$1) (ncenter$1))
                   (real_mul (icenter$2) (ncenter$2)))
                  (real_add (real_mul (icenter$1) (icenter$1))
                  (real_mul (icenter$2) (icenter$2)))) =
                  real_pow (real_add nradius iradius) 2 \/
                  real_sub
                  (real_sub
                   (real_add (real_mul (ncenter$1) (ncenter$1))
                   (real_mul (ncenter$2) (ncenter$2)))
                  (real_add (real_mul (ncenter$1) (icenter$1))
                  (real_mul (ncenter$2) (icenter$2))))
                  (real_sub
                   (real_add (real_mul (icenter$1) (ncenter$1))
                   (real_mul (icenter$2) (ncenter$2)))
                  (real_add (real_mul (icenter$1) (icenter$1))
                  (real_mul (icenter$2) (icenter$2)))) =
                  real_pow (real_sub nradius iradius) 2 [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RING),14,13,12;
              ~(real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
                (real_sub ((basis :num->real^2) 1$2)
                ((vec :num->real^2) 0$2)) =
                real_mul
                (real_sub ((basis :num->real^2) 1$1)
                ((vec :num->real^2) 0$1))
                (real_sub (c$2) ((vec :num->real^2) 0$2))) /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               ((real_inv (real_of_num 2) %
                 vector_add ((basis :num->real^2) 1) c)$
                1))
              (real_mul (ncenter$2)
              ((real_inv (real_of_num 2) %
                vector_add ((basis :num->real^2) 1) c)$
               2))))
              (real_sub
               (real_add
                (real_mul
                 ((real_inv (real_of_num 2) %
                   vector_add ((basis :num->real^2) 1) c)$
                  1)
                (ncenter$1))
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add ((basis :num->real^2) 1) c)$
                 2)
               (ncenter$2)))
              (real_add
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add ((basis :num->real^2) 1) c)$
                 1)
               ((real_inv (real_of_num 2) %
                 vector_add ((basis :num->real^2) 1) c)$
                1))
              (real_mul
               ((real_inv (real_of_num 2) %
                 vector_add ((basis :num->real^2) 1) c)$
                2)
              ((real_inv (real_of_num 2) %
                vector_add ((basis :num->real^2) 1) c)$
               2)))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               ((real_inv (real_of_num 2) %
                 vector_add c ((vec :num->real^2) 0))$
                1))
              (real_mul (ncenter$2)
              ((real_inv (real_of_num 2) %
                vector_add c ((vec :num->real^2) 0))$
               2))))
              (real_sub
               (real_add
                (real_mul
                 ((real_inv (real_of_num 2) %
                   vector_add c ((vec :num->real^2) 0))$
                  1)
                (ncenter$1))
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add c ((vec :num->real^2) 0))$
                 2)
               (ncenter$2)))
              (real_add
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add c ((vec :num->real^2) 0))$
                 1)
               ((real_inv (real_of_num 2) %
                 vector_add c ((vec :num->real^2) 0))$
                1))
              (real_mul
               ((real_inv (real_of_num 2) %
                 vector_add c ((vec :num->real^2) 0))$
                2)
              ((real_inv (real_of_num 2) %
                vector_add c ((vec :num->real^2) 0))$
               2)))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (ncenter$1) (ncenter$1))
               (real_mul (ncenter$2) (ncenter$2)))
              (real_add
               (real_mul (ncenter$1)
               ((real_inv (real_of_num 2) %
                 vector_add ((vec :num->real^2) 0)
                 ((basis :num->real^2) 1))$
                1))
              (real_mul (ncenter$2)
              ((real_inv (real_of_num 2) %
                vector_add ((vec :num->real^2) 0)
                ((basis :num->real^2) 1))$
               2))))
              (real_sub
               (real_add
                (real_mul
                 ((real_inv (real_of_num 2) %
                   vector_add ((vec :num->real^2) 0)
                   ((basis :num->real^2) 1))$
                  1)
                (ncenter$1))
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add ((vec :num->real^2) 0)
                  ((basis :num->real^2) 1))$
                 2)
               (ncenter$2)))
              (real_add
               (real_mul
                ((real_inv (real_of_num 2) %
                  vector_add ((vec :num->real^2) 0)
                  ((basis :num->real^2) 1))$
                 1)
               ((real_inv (real_of_num 2) %
                 vector_add ((vec :num->real^2) 0)
                 ((basis :num->real^2) 1))$
                1))
              (real_mul
               ((real_inv (real_of_num 2) %
                 vector_add ((vec :num->real^2) 0)
                 ((basis :num->real^2) 1))$
                2)
              ((real_inv (real_of_num 2) %
                vector_add ((vec :num->real^2) 0)
                ((basis :num->real^2) 1))$
               2)))) =
              real_pow nradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pbc$1))
              (real_mul (icenter$2) (pbc$2))))
              (real_sub
               (real_add (real_mul (pbc$1) (icenter$1))
               (real_mul (pbc$2) (icenter$2)))
              (real_add (real_mul (pbc$1) (pbc$1))
              (real_mul (pbc$2) (pbc$2)))) =
              real_pow iradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pac$1))
              (real_mul (icenter$2) (pac$2))))
              (real_sub
               (real_add (real_mul (pac$1) (icenter$1))
               (real_mul (pac$2) (icenter$2)))
              (real_add (real_mul (pac$1) (pac$1))
              (real_mul (pac$2) (pac$2)))) =
              real_pow iradius 2 /\
              real_sub
              (real_sub
               (real_add (real_mul (icenter$1) (icenter$1))
               (real_mul (icenter$2) (icenter$2)))
              (real_add (real_mul (icenter$1) (pab$1))
              (real_mul (icenter$2) (pab$2))))
              (real_sub
               (real_add (real_mul (pab$1) (icenter$1))
               (real_mul (pab$2) (icenter$2)))
              (real_add (real_mul (pab$1) (pab$1))
              (real_mul (pab$2) (pab$2)))) =
              real_pow iradius 2 /\
              real_mul (real_sub (pab$1) ((vec :num->real^2) 0$1))
              (real_sub ((basis :num->real^2) 1$2)
              ((vec :num->real^2) 0$2)) =
              real_mul
              (real_sub ((basis :num->real^2) 1$1)
              ((vec :num->real^2) 0$1))
              (real_sub (pab$2) ((vec :num->real^2) 0$2)) /\
              real_sub
              (real_sub
               (real_add
                (real_mul ((vec :num->real^2) 0$1) (icenter$1))
               (real_mul ((vec :num->real^2) 0$2) (icenter$2)))
              (real_add (real_mul ((vec :num->real^2) 0$1) (pab$1))
              (real_mul ((vec :num->real^2) 0$2) (pab$2))))
              (real_sub
               (real_add
                (real_mul ((basis :num->real^2) 1$1) (icenter$1))
               (real_mul ((basis :num->real^2) 1$2) (icenter$2)))
              (real_add (real_mul ((basis :num->real^2) 1$1) (pab$1))
              (real_mul ((basis :num->real^2) 1$2) (pab$2)))) =
              (real_of_num 0) /\
              real_mul (real_sub (pbc$1) ((basis :num->real^2) 1$1))
              (real_sub (c$2) ((basis :num->real^2) 1$2)) =
              real_mul (real_sub (c$1) ((basis :num->real^2) 1$1))
              (real_sub (pbc$2) ((basis :num->real^2) 1$2)) /\
              real_sub
              (real_sub
               (real_add
                (real_mul ((basis :num->real^2) 1$1) (icenter$1))
               (real_mul ((basis :num->real^2) 1$2) (icenter$2)))
              (real_add (real_mul ((basis :num->real^2) 1$1) (pbc$1))
              (real_mul ((basis :num->real^2) 1$2) (pbc$2))))
              (real_sub
               (real_add (real_mul (c$1) (icenter$1))
               (real_mul (c$2) (icenter$2)))
              (real_add (real_mul (c$1) (pbc$1))
              (real_mul (c$2) (pbc$2)))) =
              (real_of_num 0) /\
              real_mul (real_sub (pac$1) ((vec :num->real^2) 0$1))
              (real_sub (c$2) ((vec :num->real^2) 0$2)) =
              real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
              (real_sub (pac$2) ((vec :num->real^2) 0$2)) /\
              real_sub
              (real_sub
               (real_add
                (real_mul ((vec :num->real^2) 0$1) (icenter$1))
               (real_mul ((vec :num->real^2) 0$2) (icenter$2)))
              (real_add (real_mul ((vec :num->real^2) 0$1) (pac$1))
              (real_mul ((vec :num->real^2) 0$2) (pac$2))))
              (real_sub
               (real_add (real_mul (c$1) (icenter$1))
               (real_mul (c$2) (icenter$2)))
              (real_add (real_mul (c$1) (pac$1))
              (real_mul (c$2) (pac$2)))) =
              (real_of_num 0)
              ==> real_sub
                  (real_sub
                   (real_add (real_mul (ncenter$1) (ncenter$1))
                   (real_mul (ncenter$2) (ncenter$2)))
                  (real_add (real_mul (ncenter$1) (icenter$1))
                  (real_mul (ncenter$2) (icenter$2))))
                  (real_sub
                   (real_add (real_mul (icenter$1) (ncenter$1))
                   (real_mul (icenter$2) (ncenter$2)))
                  (real_add (real_mul (icenter$1) (icenter$1))
                  (real_mul (icenter$2) (icenter$2)))) =
                  real_pow (real_add nradius iradius) 2 \/
                  real_sub
                  (real_sub
                   (real_add (real_mul (ncenter$1) (ncenter$1))
                   (real_mul (ncenter$2) (ncenter$2)))
                  (real_add (real_mul (ncenter$1) (icenter$1))
                  (real_mul (ncenter$2) (icenter$2))))
                  (real_sub
                   (real_add (real_mul (icenter$1) (ncenter$1))
                   (real_mul (icenter$2) (ncenter$2)))
                  (real_add (real_mul (icenter$1) (icenter$1))
                  (real_mul (icenter$2) (icenter$2)))) =
                  real_pow (real_sub nradius iradius) 2 [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_SUB_COMPONENT;
  VEC_COMPONENT;
  VECTOR_MUL_COMPONENT;
  BASIS_COMPONENT;
  DIMINDEX_2;
  ARITH]),14,13,12,15;
              ~(real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
                (real_sub ((basis :num->real^2) 1$2)
                ((vec :num->real^2) 0$2)) =
                real_mul
                (real_sub ((basis :num->real^2) 1$1)
                ((vec :num->real^2) 0$1))
                (real_sub (c$2) ((vec :num->real^2) 0$2))) /\
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add ((basis :num->real^2) 1) c) dot
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add ((basis :num->real^2) 1) c) =
              real_pow nradius 2 /\
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add c ((vec :num->real^2) 0)) dot
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add c ((vec :num->real^2) 0)) =
              real_pow nradius 2 /\
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add ((vec :num->real^2) 0)
               ((basis :num->real^2) 1)) dot
              vector_sub ncenter
              (real_inv (real_of_num 2) %
               vector_add ((vec :num->real^2) 0)
               ((basis :num->real^2) 1)) =
              real_pow nradius 2 /\
              vector_sub icenter pbc dot vector_sub icenter pbc =
              real_pow iradius 2 /\
              vector_sub icenter pac dot vector_sub icenter pac =
              real_pow iradius 2 /\
              vector_sub icenter pab dot vector_sub icenter pab =
              real_pow iradius 2 /\
              real_mul (real_sub (pab$1) ((vec :num->real^2) 0$1))
              (real_sub ((basis :num->real^2) 1$2)
              ((vec :num->real^2) 0$2)) =
              real_mul
              (real_sub ((basis :num->real^2) 1$1)
              ((vec :num->real^2) 0$1))
              (real_sub (pab$2) ((vec :num->real^2) 0$2)) /\
              vector_sub ((vec :num->real^2) 0)
              ((basis :num->real^2) 1) dot
              vector_sub icenter pab =
              (real_of_num 0) /\
              real_mul (real_sub (pbc$1) ((basis :num->real^2) 1$1))
              (real_sub (c$2) ((basis :num->real^2) 1$2)) =
              real_mul (real_sub (c$1) ((basis :num->real^2) 1$1))
              (real_sub (pbc$2) ((basis :num->real^2) 1$2)) /\
              vector_sub ((basis :num->real^2) 1) c dot
              vector_sub icenter pbc =
              (real_of_num 0) /\
              real_mul (real_sub (pac$1) ((vec :num->real^2) 0$1))
              (real_sub (c$2) ((vec :num->real^2) 0$2)) =
              real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
              (real_sub (pac$2) ((vec :num->real^2) 0$2)) /\
              vector_sub ((vec :num->real^2) 0) c dot
              vector_sub icenter pac =
              (real_of_num 0)
              ==> vector_sub ncenter icenter dot
                  vector_sub ncenter icenter =
                  real_pow (real_add nradius iradius) 2 \/
                  vector_sub ncenter icenter dot
                  vector_sub ncenter icenter =
                  real_pow (real_sub nradius iradius) 2 [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DOT_2; DOT_LSUB; DOT_RSUB]),14,13,12,16;
              ~(real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
                (real_sub ((basis :num->real^2) 1$2)
                ((vec :num->real^2) 0$2)) =
                real_mul
                (real_sub ((basis :num->real^2) 1$1)
                ((vec :num->real^2) 0$1))
                (real_sub (c$2) ((vec :num->real^2) 0$2))) /\
              vector_sub ncenter mbc dot vector_sub ncenter mbc =
              real_pow nradius 2 /\
              vector_sub ncenter mac dot vector_sub ncenter mac =
              real_pow nradius 2 /\
              vector_sub ncenter mab dot vector_sub ncenter mab =
              real_pow nradius 2 /\
              vector_sub icenter pbc dot vector_sub icenter pbc =
              real_pow iradius 2 /\
              vector_sub icenter pac dot vector_sub icenter pac =
              real_pow iradius 2 /\
              vector_sub icenter pab dot vector_sub icenter pab =
              real_pow iradius 2 /\
              real_mul (real_sub (pab$1) ((vec :num->real^2) 0$1))
              (real_sub ((basis :num->real^2) 1$2)
              ((vec :num->real^2) 0$2)) =
              real_mul
              (real_sub ((basis :num->real^2) 1$1)
              ((vec :num->real^2) 0$1))
              (real_sub (pab$2) ((vec :num->real^2) 0$2)) /\
              vector_sub ((vec :num->real^2) 0)
              ((basis :num->real^2) 1) dot
              vector_sub icenter pab =
              (real_of_num 0) /\
              real_mul (real_sub (pbc$1) ((basis :num->real^2) 1$1))
              (real_sub (c$2) ((basis :num->real^2) 1$2)) =
              real_mul (real_sub (c$1) ((basis :num->real^2) 1$1))
              (real_sub (pbc$2) ((basis :num->real^2) 1$2)) /\
              vector_sub ((basis :num->real^2) 1) c dot
              vector_sub icenter pbc =
              (real_of_num 0) /\
              real_mul (real_sub (pac$1) ((vec :num->real^2) 0$1))
              (real_sub (c$2) ((vec :num->real^2) 0$2)) =
              real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
              (real_sub (pac$2) ((vec :num->real^2) 0$2)) /\
              vector_sub ((vec :num->real^2) 0) c dot
              vector_sub icenter pac =
              (real_of_num 0)
              ==> vector_sub ncenter icenter dot
                  vector_sub ncenter icenter =
                  real_pow (real_add nradius iradius) 2 \/
                  vector_sub ncenter icenter dot
                  vector_sub ncenter icenter =
                  real_pow (real_sub nradius iradius) 2 [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [midpoint]),14,13,12,17;
              ~(real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
                (real_sub ((basis :num->real^2) 1$2)
                ((vec :num->real^2) 0$2)) =
                real_mul
                (real_sub ((basis :num->real^2) 1$1)
                ((vec :num->real^2) 0$1))
                (real_sub (c$2) ((vec :num->real^2) 0$2))) /\
              real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
              real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
              real_mul (real_sub (pab$1) ((vec :num->real^2) 0$1))
              (real_sub ((basis :num->real^2) 1$2)
              ((vec :num->real^2) 0$2)) =
              real_mul
              (real_sub ((basis :num->real^2) 1$1)
              ((vec :num->real^2) 0$1))
              (real_sub (pab$2) ((vec :num->real^2) 0$2)) /\
              orthogonal
              (vector_sub ((vec :num->real^2) 0)
              ((basis :num->real^2) 1))
              (vector_sub icenter pab) /\
              real_mul (real_sub (pbc$1) ((basis :num->real^2) 1$1))
              (real_sub (c$2) ((basis :num->real^2) 1$2)) =
              real_mul (real_sub (c$1) ((basis :num->real^2) 1$1))
              (real_sub (pbc$2) ((basis :num->real^2) 1$2)) /\
              orthogonal (vector_sub ((basis :num->real^2) 1) c)
              (vector_sub icenter pbc) /\
              real_mul (real_sub (pac$1) ((vec :num->real^2) 0$1))
              (real_sub (c$2) ((vec :num->real^2) 0$2)) =
              real_mul (real_sub (c$1) ((vec :num->real^2) 0$1))
              (real_sub (pac$2) ((vec :num->real^2) 0$2)) /\
              orthogonal (vector_sub ((vec :num->real^2) 0) c)
              (vector_sub icenter pac)
              ==> real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_add nradius iradius) 2 \/
                  real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_sub nradius iradius) 2 [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [orthogonal; dist; NORM_POW_2]),14,13,12,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_3_2D]),14,13,12,19;
          qed
            by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) MP_TAC))),11;
          !mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
              midpoint (vec 0,(real_of_num 1) % basis 1) = mab /\
              midpoint ((real_of_num 1) % basis 1,(c :real^2)) = mbc /\
              midpoint ((c :real^2),vec 0) = mac /\
              ~collinear
               {vec 0, (real_of_num 1) % basis 1, (c :real^2)} /\
              real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
              real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
              real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
              real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
              collinear {vec 0, (real_of_num 1) % basis 1, pab} /\
              orthogonal
              (vector_sub (vec 0) ((real_of_num 1) % basis 1))
              (vector_sub icenter pab) /\
              collinear {(real_of_num 1) % basis 1, (c :real^2), pbc} /\
              orthogonal
              (vector_sub ((real_of_num 1) % basis 1) (c :real^2))
              (vector_sub icenter pbc) /\
              collinear {vec 0, (c :real^2), pac} /\
              orthogonal (vector_sub (vec 0) (c :real^2))
              (vector_sub icenter pac)
              ==> real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_add nradius iradius) 2 \/
                  real_pow (distance (ncenter,icenter)) 2 =
                  real_pow (real_sub nradius iradius) 2 [20]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VECTOR_MUL_LID]),10;
          b = (real_of_num 1)
          ==> (!mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
                   midpoint (vec 0,b % basis 1) = mab /\
                   midpoint (b % basis 1,(c :real^2)) = mbc /\
                   midpoint ((c :real^2),vec 0) = mac /\
                   ~collinear {vec 0, b % basis 1, (c :real^2)} /\
                   real_pow (distance (ncenter,mbc)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (ncenter,mac)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (ncenter,mab)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (icenter,pbc)) 2 =
                   real_pow iradius 2 /\
                   real_pow (distance (icenter,pac)) 2 =
                   real_pow iradius 2 /\
                   real_pow (distance (icenter,pab)) 2 =
                   real_pow iradius 2 /\
                   collinear {vec 0, b % basis 1, pab} /\
                   orthogonal (vector_sub (vec 0) (b % basis 1))
                   (vector_sub icenter pab) /\
                   collinear {b % basis 1, (c :real^2), pbc} /\
                   orthogonal (vector_sub (b % basis 1) (c :real^2))
                   (vector_sub icenter pbc) /\
                   collinear {vec 0, (c :real^2), pac} /\
                   orthogonal (vector_sub (vec 0) (c :real^2))
                   (vector_sub icenter pac)
                   ==> real_pow (distance (ncenter,icenter)) 2 =
                       real_pow (real_add nradius iradius) 2 \/
                       real_pow (distance (ncenter,icenter)) 2 =
                       real_pow (real_sub nradius iradius) 2) [21]
            by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),20;
          real_mul b (real_of_num 1) = (real_of_num 1)
          ==> (!mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
                   midpoint (vec 0,b % basis 1) = mab /\
                   midpoint (b % basis 1,(c :real^2)) = mbc /\
                   midpoint ((c :real^2),vec 0) = mac /\
                   ~collinear {vec 0, b % basis 1, (c :real^2)} /\
                   real_pow (distance (ncenter,mbc)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (ncenter,mac)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (ncenter,mab)) 2 =
                   real_pow nradius 2 /\
                   real_pow (distance (icenter,pbc)) 2 =
                   real_pow iradius 2 /\
                   real_pow (distance (icenter,pac)) 2 =
                   real_pow iradius 2 /\
                   real_pow (distance (icenter,pab)) 2 =
                   real_pow iradius 2 /\
                   collinear {vec 0, b % basis 1, pab} /\
                   orthogonal (vector_sub (vec 0) (b % basis 1))
                   (vector_sub icenter pab) /\
                   collinear {b % basis 1, (c :real^2), pbc} /\
                   orthogonal (vector_sub (b % basis 1) (c :real^2))
                   (vector_sub icenter pbc) /\
                   collinear {vec 0, (c :real^2), pac} /\
                   orthogonal (vector_sub (vec 0) (c :real^2))
                   (vector_sub icenter pac)
                   ==> real_pow (distance (ncenter,icenter)) 2 =
                       real_pow (real_add nradius iradius) 2 \/
                       real_pow (distance (ncenter,icenter)) 2 =
                       real_pow (real_sub nradius iradius) 2) [22]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RID]),21;
        qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),22;
        !b.
            real_le (real_of_num 0) b
            ==> vector_norm (b % (basis 1 :real^2)) = (real_of_num 1)
            ==> (!mbc mac mab pab pbc c pac ncenter icenter nradius iradius.
                     midpoint (vec 0,b % (basis 1 :real^2)) = mab /\
                     midpoint (b % (basis 1 :real^2),c) = mbc /\
                     midpoint (c,vec 0) = mac /\
                     ~collinear {vec 0, b % (basis 1 :real^2), c} /\
                     real_pow (distance (ncenter,mbc)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mac)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mab)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (icenter,pbc)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pac)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pab)) 2 =
                     real_pow iradius 2 /\
                     collinear {vec 0, b % (basis 1 :real^2), pab} /\
                     orthogonal
                     (vector_sub (vec 0) (b % (basis 1 :real^2)))
                     (vector_sub icenter pab) /\
                     collinear {b % (basis 1 :real^2), c, pbc} /\
                     orthogonal (vector_sub (b % (basis 1 :real^2)) c)
                     (vector_sub icenter pbc) /\
                     collinear {vec 0, c, pac} /\
                     orthogonal (vector_sub (vec 0) c)
                     (vector_sub icenter pac)
                     ==> real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_add nradius iradius) 2 \/
                         real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_sub nradius iradius) 2) [23]
          by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH; real_abs]),9;
        !(b :real^2).
            vector_norm (b :real^2) = (real_of_num 1)
            ==> (!mbc mac mab pab pbc c pac ncenter icenter nradius iradius.
                     midpoint (vec 0,(b :real^2)) = mab /\
                     midpoint ((b :real^2),c) = mbc /\
                     midpoint (c,vec 0) = mac /\
                     ~collinear {vec 0, (b :real^2), c} /\
                     real_pow (distance (ncenter,mbc)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mac)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (ncenter,mab)) 2 =
                     real_pow nradius 2 /\
                     real_pow (distance (icenter,pbc)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pac)) 2 =
                     real_pow iradius 2 /\
                     real_pow (distance (icenter,pab)) 2 =
                     real_pow iradius 2 /\
                     collinear {vec 0, (b :real^2), pab} /\
                     orthogonal (vector_sub (vec 0) (b :real^2))
                     (vector_sub icenter pab) /\
                     collinear {(b :real^2), c, pbc} /\
                     orthogonal (vector_sub (b :real^2) c)
                     (vector_sub icenter pbc) /\
                     collinear {vec 0, c, pac} /\
                     orthogonal (vector_sub (vec 0) c)
                     (vector_sub icenter pac)
                     ==> real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_add nradius iradius) 2 \/
                         real_pow (distance (ncenter,icenter)) 2 =
                         real_pow (real_sub nradius iradius) 2) [24]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_BASIS_MULTIPLE_TAC 1 (parse_term "b:real^2")),23;
        (!mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
             midpoint (vec 0,vec 0) = mab /\
             midpoint (vec 0,(c :real^2)) = mbc /\
             midpoint ((c :real^2),vec 0) = mac /\
             ~collinear {vec 0, vec 0, (c :real^2)} /\
             real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
             real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
             real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
             real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
             real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
             real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
             collinear {vec 0, vec 0, pab} /\
             orthogonal (vector_sub (vec 0) (vec 0))
             (vector_sub icenter pab) /\
             collinear {vec 0, (c :real^2), pbc} /\
             orthogonal (vector_sub (vec 0) (c :real^2))
             (vector_sub icenter pbc) /\
             collinear {vec 0, (c :real^2), pac} /\
             orthogonal (vector_sub (vec 0) (c :real^2))
             (vector_sub icenter pac)
             ==> real_pow (distance (ncenter,icenter)) 2 =
                 real_pow (real_add nradius iradius) 2 \/
                 real_pow (distance (ncenter,icenter)) 2 =
                 real_pow (real_sub nradius iradius) 2) /\
        (!b.
             vector_norm b = (real_of_num 1)
             ==> (!mbc mac mab pab pbc (c :real^2) pac ncenter icenter nradius iradius.
                      midpoint (vec 0,b) = mab /\
                      midpoint (b,(c :real^2)) = mbc /\
                      midpoint ((c :real^2),vec 0) = mac /\
                      ~collinear {vec 0, b, (c :real^2)} /\
                      real_pow (distance (ncenter,mbc)) 2 =
                      real_pow nradius 2 /\
                      real_pow (distance (ncenter,mac)) 2 =
                      real_pow nradius 2 /\
                      real_pow (distance (ncenter,mab)) 2 =
                      real_pow nradius 2 /\
                      real_pow (distance (icenter,pbc)) 2 =
                      real_pow iradius 2 /\
                      real_pow (distance (icenter,pac)) 2 =
                      real_pow iradius 2 /\
                      real_pow (distance (icenter,pab)) 2 =
                      real_pow iradius 2 /\
                      collinear {vec 0, b, pab} /\
                      orthogonal (vector_sub (vec 0) b)
                      (vector_sub icenter pab) /\
                      collinear {b, (c :real^2), pbc} /\
                      orthogonal (vector_sub b (c :real^2))
                      (vector_sub icenter pbc) /\
                      collinear {vec 0, (c :real^2), pac} /\
                      orthogonal (vector_sub (vec 0) (c :real^2))
                      (vector_sub icenter pac)
                      ==> real_pow (distance (ncenter,icenter)) 2 =
                          real_pow (real_add nradius iradius) 2 \/
                          real_pow (distance (ncenter,icenter)) 2 =
                          real_pow (real_sub nradius iradius) 2)) [25]
          by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,24;
        !mbc mac mab pab (b :real^2) pbc c pac ncenter icenter nradius iradius.
            midpoint (vec 0,(b :real^2)) = mab /\
            midpoint ((b :real^2),c) = mbc /\
            midpoint (c,vec 0) = mac /\
            ~collinear {vec 0, (b :real^2), c} /\
            real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
            real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
            real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
            real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
            real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
            real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
            collinear {vec 0, (b :real^2), pab} /\
            orthogonal (vector_sub (vec 0) (b :real^2))
            (vector_sub icenter pab) /\
            collinear {(b :real^2), c, pbc} /\
            orthogonal (vector_sub (b :real^2) c)
            (vector_sub icenter pbc) /\
            collinear {vec 0, c, pac} /\
            orthogonal (vector_sub (vec 0) c) (vector_sub icenter pac)
            ==> real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_add nradius iradius) 2 \/
                real_pow (distance (ncenter,icenter)) 2 =
                real_pow (real_sub nradius iradius) 2 [26]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_NORMALIZE_TAC (parse_term "b:real^2")),25;
        midpoint (a,b) = mab /\
        midpoint (b,c) = mbc /\
        midpoint (c,a) = mac /\
        ~collinear {a, b, c} /\
        real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
        real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
        collinear {a, b, pab} /\
        orthogonal (vector_sub a b) (vector_sub icenter pab) /\
        collinear {b, c, pbc} /\
        orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
        collinear {a, c, pac} /\
        orthogonal (vector_sub a c) (vector_sub icenter pac)
        ==> real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_add nradius iradius) 2 \/
            real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_sub nradius iradius) 2 [27]
          by MIZ3_HOL_BRANCHES [] 1 (GEOM_ORIGIN_TAC (parse_term "a:real^2")),26;
        ~collinear {a, b, c} /\
        midpoint (a,b) = mab /\
        midpoint (b,c) = mbc /\
        midpoint (c,a) = mac /\
        real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
        real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
        collinear {a, b, pab} /\
        orthogonal (vector_sub a b) (vector_sub icenter pab) /\
        collinear {b, c, pbc} /\
        orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
        collinear {a, c, pac} /\
        orthogonal (vector_sub a c) (vector_sub icenter pac)
        ==> real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_add nradius iradius) 2 \/
            real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_sub nradius iradius) 2 [28]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term "a /\\ b /\\ c /\\ d /\\ e <=> b /\\ c /\\ d /\\ a /\\ e")]),27;
        ~collinear {a, b, c} /\
        midpoint (a,b) = mab /\
        midpoint (b,c) = mbc /\
        midpoint (c,a) = mac /\
        real_pow (distance (ncenter,mbc)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mac)) 2 = real_pow nradius 2 /\
        real_pow (distance (ncenter,mab)) 2 = real_pow nradius 2 /\
        real_pow (distance (icenter,pbc)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pac)) 2 = real_pow iradius 2 /\
        real_pow (distance (icenter,pab)) 2 = real_pow iradius 2 /\
        collinear {a, b, pab} /\
        orthogonal (vector_sub a b) (vector_sub icenter pab) /\
        collinear {b, c, pbc} /\
        orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
        collinear {a, c, pac} /\
        orthogonal (vector_sub a c) (vector_sub icenter pac)
        ==> real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_add nradius iradius) 2 \/
            real_pow (distance (ncenter,icenter)) 2 =
            real_pow (real_abs (real_sub nradius iradius)) 2 [29]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW2_ABS]),7,6,28;
        ~collinear {a, b, c} /\
        midpoint (a,b) = mab /\
        midpoint (b,c) = mbc /\
        midpoint (c,a) = mac /\
        vector_sub ncenter mbc dot vector_sub ncenter mbc =
        real_pow nradius 2 /\
        vector_sub ncenter mac dot vector_sub ncenter mac =
        real_pow nradius 2 /\
        vector_sub ncenter mab dot vector_sub ncenter mab =
        real_pow nradius 2 /\
        vector_sub icenter pbc dot vector_sub icenter pbc =
        real_pow iradius 2 /\
        vector_sub icenter pac dot vector_sub icenter pac =
        real_pow iradius 2 /\
        vector_sub icenter pab dot vector_sub icenter pab =
        real_pow iradius 2 /\
        collinear {a, b, pab} /\
        orthogonal (vector_sub a b) (vector_sub icenter pab) /\
        collinear {b, c, pbc} /\
        orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
        collinear {a, c, pac} /\
        orthogonal (vector_sub a c) (vector_sub icenter pac)
        ==> real_le (real_of_num 0) (real_add nradius iradius) /\
            vector_sub ncenter icenter dot vector_sub ncenter icenter =
            real_pow (real_add nradius iradius) 2 \/
            real_le (real_of_num 0)
            (real_abs (real_sub nradius iradius)) /\
            vector_sub ncenter icenter dot vector_sub ncenter icenter =
            real_pow (real_abs (real_sub nradius iradius)) 2 [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [REAL_LE_ADD; REAL_ABS_POS; GSYM NORM_POW_2; GSYM dist]),7,6,29;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [dist; NORM_EQ_SQUARE]),7,6,30;
      ~collinear {a, b, c} /\
      midpoint (a,b) = mab /\
      midpoint (b,c) = mbc /\
      midpoint (c,a) = mac /\
      distance (ncenter,mbc) = nradius /\
      distance (ncenter,mac) = nradius /\
      distance (ncenter,mab) = nradius /\
      distance (icenter,pbc) = iradius /\
      distance (icenter,pac) = iradius /\
      distance (icenter,pab) = iradius /\
      collinear {a, b, pab} /\
      orthogonal (vector_sub a b) (vector_sub icenter pab) /\
      collinear {b, c, pbc} /\
      orthogonal (vector_sub b c) (vector_sub icenter pbc) /\
      collinear {a, c, pac} /\
      orthogonal (vector_sub a c) (vector_sub icenter pac)
      ==> real_le (real_of_num 0) nradius /\
          real_le (real_of_num 0) iradius /\
          (distance (ncenter,icenter) = real_add nradius iradius \/
           distance (ncenter,icenter) =
           real_abs (real_sub nradius iradius)) [31] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY
  (fun t -> thenl_ (ASM_CASES_TAC t) [ALL_TAC; ASM_MESON_TAC [DIST_POS_LE]])
  [parse_term "&0 <= nradius"; parse_term "&0 <= iradius"]),5;
      real_le (real_of_num 0) nradius /\
      real_le (real_of_num 0) iradius /\
      (distance (ncenter,icenter) = real_add nradius iradius \/
       distance (ncenter,icenter) = real_abs (real_sub nradius iradius)) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,31;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC CIRCLES_TANGENT),4,32;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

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
!a b c mbc mac mab fbc fac fab ncenter nradius.
    ~collinear {a, b, c} /\
    midpoint (a,b) = mab /\
    midpoint (b,c) = mbc /\
    midpoint (c,a) = mac /\
    distance (ncenter,mbc) = nradius /\
    distance (ncenter,mac) = nradius /\
    distance (ncenter,mab) = nradius /\
    collinear {a, b, fab} /\
    orthogonal (vector_sub a b) (vector_sub c fab) /\
    collinear {b, c, fbc} /\
    orthogonal (vector_sub b c) (vector_sub a fbc) /\
    collinear {c, a, fac} /\
    orthogonal (vector_sub c a) (vector_sub b fac) /\
    collinear {oc, a, fbc} /\
    collinear {oc, b, fac} /\
    collinear {oc, c, fab}
    ==> distance (ncenter,midpoint (oc,a)) = nradius /\
        distance (ncenter,midpoint (oc,b)) = nradius /\
        distance (ncenter,midpoint (oc,c)) = nradius [1]
proof
  !mbc mac mab fbc fac fab a b ncenter c nradius.
      ~collinear {a, b, c} /\
      midpoint (a,b) = mab /\
      midpoint (b,c) = mbc /\
      midpoint (c,a) = mac /\
      distance (ncenter,mbc) = nradius /\
      distance (ncenter,mac) = nradius /\
      distance (ncenter,mab) = nradius /\
      collinear {a, b, fab} /\
      orthogonal (vector_sub a b) (vector_sub c fab) /\
      collinear {b, c, fbc} /\
      orthogonal (vector_sub b c) (vector_sub a fbc) /\
      collinear {c, a, fac} /\
      orthogonal (vector_sub c a) (vector_sub b fac) /\
      collinear {oc, a, fbc} /\
      collinear {oc, b, fac} /\
      collinear {oc, c, fab}
      ==> distance (ncenter,midpoint (oc,a)) = nradius /\
          distance (ncenter,midpoint (oc,b)) = nradius /\
          distance (ncenter,midpoint (oc,c)) = nradius [2]
  proof
    let mbc mac mab fbc fac fab a b ncenter c be real^2;
    let nradius be real;
    mac = midpoint (c,a)
    ==> mbc = midpoint (b,c)
    ==> mab = midpoint (a,b)
    ==> ~collinear {a, b, c} /\
    distance (ncenter,mbc) = nradius /\
    distance (ncenter,mac) = nradius /\
    distance (ncenter,mab) = nradius /\
    collinear {a, b, fab} /\
    orthogonal (vector_sub a b) (vector_sub c fab) /\
    collinear {b, c, fbc} /\
    orthogonal (vector_sub b c) (vector_sub a fbc) /\
    collinear {c, a, fac} /\
    orthogonal (vector_sub c a) (vector_sub b fac) /\
    collinear {oc, a, fbc} /\
    collinear {oc, b, fac} /\
    collinear {oc, c, fab}
    ==> distance (ncenter,midpoint (oc,a)) = nradius /\
    distance (ncenter,midpoint (oc,b)) = nradius /\
    distance (ncenter,midpoint (oc,c)) = nradius [3]
    proof
      assume mac = midpoint (c,a) [4];
      assume mbc = midpoint (b,c) [5];
      assume mab = midpoint (a,b) [6];
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))))) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (a$1) (c$1)) (real_mul (a$2) (c$2)))
      (real_add (real_mul (a$1) (fab$1)) (real_mul (a$2) (fab$2))))
      (real_sub
       (real_add (real_mul (b$1) (c$1)) (real_mul (b$2) (c$2)))
      (real_add (real_mul (b$1) (fab$1)) (real_mul (b$2) (fab$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (b$1) (a$1)) (real_mul (b$2) (a$2)))
      (real_add (real_mul (b$1) (fbc$1)) (real_mul (b$2) (fbc$2))))
      (real_sub
       (real_add (real_mul (c$1) (a$1)) (real_mul (c$2) (a$2)))
      (real_add (real_mul (c$1) (fbc$1)) (real_mul (c$2) (fbc$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (c$1) (b$1)) (real_mul (c$2) (b$2)))
      (real_add (real_mul (c$1) (fac$1)) (real_mul (c$2) (fac$2))))
      (real_sub
       (real_add (real_mul (a$1) (b$1)) (real_mul (a$2) (b$2)))
      (real_add (real_mul (a$1) (fac$1)) (real_mul (a$2) (fac$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> real_sub
          (real_sub
           (real_add (real_mul (ncenter$1) (ncenter$1))
           (real_mul (ncenter$2) (ncenter$2)))
          (real_add
           (real_mul (ncenter$1)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (a$1))))
          (real_mul (ncenter$2)
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (a$2))))))
          (real_sub
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (a$1)))
            (ncenter$1))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (a$2)))
           (ncenter$2)))
          (real_add
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (a$1)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (a$1))))
          (real_mul
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (a$2)))
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (a$2)))))) =
          real_pow nradius 2 /\
          real_sub
          (real_sub
           (real_add (real_mul (ncenter$1) (ncenter$1))
           (real_mul (ncenter$2) (ncenter$2)))
          (real_add
           (real_mul (ncenter$1)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (b$1))))
          (real_mul (ncenter$2)
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (b$2))))))
          (real_sub
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (b$1)))
            (ncenter$1))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (b$2)))
           (ncenter$2)))
          (real_add
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (b$1)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (b$1))))
          (real_mul
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (b$2)))
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (b$2)))))) =
          real_pow nradius 2 /\
          real_sub
          (real_sub
           (real_add (real_mul (ncenter$1) (ncenter$1))
           (real_mul (ncenter$2) (ncenter$2)))
          (real_add
           (real_mul (ncenter$1)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (c$1))))
          (real_mul (ncenter$2)
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (c$2))))))
          (real_sub
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (c$1)))
            (ncenter$1))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (c$2)))
           (ncenter$2)))
          (real_add
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (c$1)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (c$1))))
          (real_mul
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (c$2)))
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (c$2)))))) =
          real_pow nradius 2 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RING),6,5,4;
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (b$1) (c$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (b$2) (c$2)))))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (c$1) (a$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (c$2) (a$2)))))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1))))
       (real_mul (ncenter$2)
       (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2))))))
       (real_sub
        (real_add
         (real_mul
          (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1)))
         (ncenter$1))
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))
        (ncenter$2)))
       (real_add
        (real_mul
         (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1)))
        (real_mul (real_inv (real_of_num 2)) (real_add (a$1) (b$1))))
       (real_mul
        (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))
       (real_mul (real_inv (real_of_num 2)) (real_add (a$2) (b$2)))))) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (a$1) (c$1)) (real_mul (a$2) (c$2)))
      (real_add (real_mul (a$1) (fab$1)) (real_mul (a$2) (fab$2))))
      (real_sub
       (real_add (real_mul (b$1) (c$1)) (real_mul (b$2) (c$2)))
      (real_add (real_mul (b$1) (fab$1)) (real_mul (b$2) (fab$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (b$1) (a$1)) (real_mul (b$2) (a$2)))
      (real_add (real_mul (b$1) (fbc$1)) (real_mul (b$2) (fbc$2))))
      (real_sub
       (real_add (real_mul (c$1) (a$1)) (real_mul (c$2) (a$2)))
      (real_add (real_mul (c$1) (fbc$1)) (real_mul (c$2) (fbc$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (c$1) (b$1)) (real_mul (c$2) (b$2)))
      (real_add (real_mul (c$1) (fac$1)) (real_mul (c$2) (fac$2))))
      (real_sub
       (real_add (real_mul (a$1) (b$1)) (real_mul (a$2) (b$2)))
      (real_add (real_mul (a$1) (fac$1)) (real_mul (a$2) (fac$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> (real_le (real_of_num 0) nradius /\
           real_sub
           (real_sub
            (real_add (real_mul (ncenter$1) (ncenter$1))
            (real_mul (ncenter$2) (ncenter$2)))
           (real_add
            (real_mul (ncenter$1)
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (a$1))))
           (real_mul (ncenter$2)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (a$2))))))
           (real_sub
            (real_add
             (real_mul
              (real_mul (real_inv (real_of_num 2))
              (real_add (oc$1) (a$1)))
             (ncenter$1))
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$2) (a$2)))
            (ncenter$2)))
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (a$1)))
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (a$1))))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (a$2)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (a$2)))))) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           real_sub
           (real_sub
            (real_add (real_mul (ncenter$1) (ncenter$1))
            (real_mul (ncenter$2) (ncenter$2)))
           (real_add
            (real_mul (ncenter$1)
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (b$1))))
           (real_mul (ncenter$2)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (b$2))))))
           (real_sub
            (real_add
             (real_mul
              (real_mul (real_inv (real_of_num 2))
              (real_add (oc$1) (b$1)))
             (ncenter$1))
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$2) (b$2)))
            (ncenter$2)))
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (b$1)))
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (b$1))))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (b$2)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (b$2)))))) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          real_sub
          (real_sub
           (real_add (real_mul (ncenter$1) (ncenter$1))
           (real_mul (ncenter$2) (ncenter$2)))
          (real_add
           (real_mul (ncenter$1)
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (c$1))))
          (real_mul (ncenter$2)
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (c$2))))))
          (real_sub
           (real_add
            (real_mul
             (real_mul (real_inv (real_of_num 2))
             (real_add (oc$1) (c$1)))
            (ncenter$1))
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$2) (c$2)))
           (ncenter$2)))
          (real_add
           (real_mul
            (real_mul (real_inv (real_of_num 2))
            (real_add (oc$1) (c$1)))
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$1) (c$1))))
          (real_mul
           (real_mul (real_inv (real_of_num 2))
           (real_add (oc$2) (c$2)))
          (real_mul (real_inv (real_of_num 2)) (real_add (oc$2) (c$2)))))) =
          real_pow nradius 2 [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),6,5,4,7;
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        ((real_inv (real_of_num 2) % vector_add b c)$1))
       (real_mul (ncenter$2)
       ((real_inv (real_of_num 2) % vector_add b c)$2))))
       (real_sub
        (real_add
         (real_mul ((real_inv (real_of_num 2) % vector_add b c)$1)
         (ncenter$1))
        (real_mul ((real_inv (real_of_num 2) % vector_add b c)$2)
        (ncenter$2)))
       (real_add
        (real_mul ((real_inv (real_of_num 2) % vector_add b c)$1)
        ((real_inv (real_of_num 2) % vector_add b c)$1))
       (real_mul ((real_inv (real_of_num 2) % vector_add b c)$2)
       ((real_inv (real_of_num 2) % vector_add b c)$2)))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        ((real_inv (real_of_num 2) % vector_add c a)$1))
       (real_mul (ncenter$2)
       ((real_inv (real_of_num 2) % vector_add c a)$2))))
       (real_sub
        (real_add
         (real_mul ((real_inv (real_of_num 2) % vector_add c a)$1)
         (ncenter$1))
        (real_mul ((real_inv (real_of_num 2) % vector_add c a)$2)
        (ncenter$2)))
       (real_add
        (real_mul ((real_inv (real_of_num 2) % vector_add c a)$1)
        ((real_inv (real_of_num 2) % vector_add c a)$1))
       (real_mul ((real_inv (real_of_num 2) % vector_add c a)$2)
       ((real_inv (real_of_num 2) % vector_add c a)$2)))) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       real_sub
       (real_sub
        (real_add (real_mul (ncenter$1) (ncenter$1))
        (real_mul (ncenter$2) (ncenter$2)))
       (real_add
        (real_mul (ncenter$1)
        ((real_inv (real_of_num 2) % vector_add a b)$1))
       (real_mul (ncenter$2)
       ((real_inv (real_of_num 2) % vector_add a b)$2))))
       (real_sub
        (real_add
         (real_mul ((real_inv (real_of_num 2) % vector_add a b)$1)
         (ncenter$1))
        (real_mul ((real_inv (real_of_num 2) % vector_add a b)$2)
        (ncenter$2)))
       (real_add
        (real_mul ((real_inv (real_of_num 2) % vector_add a b)$1)
        ((real_inv (real_of_num 2) % vector_add a b)$1))
       (real_mul ((real_inv (real_of_num 2) % vector_add a b)$2)
       ((real_inv (real_of_num 2) % vector_add a b)$2)))) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (a$1) (c$1)) (real_mul (a$2) (c$2)))
      (real_add (real_mul (a$1) (fab$1)) (real_mul (a$2) (fab$2))))
      (real_sub
       (real_add (real_mul (b$1) (c$1)) (real_mul (b$2) (c$2)))
      (real_add (real_mul (b$1) (fab$1)) (real_mul (b$2) (fab$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (b$1) (a$1)) (real_mul (b$2) (a$2)))
      (real_add (real_mul (b$1) (fbc$1)) (real_mul (b$2) (fbc$2))))
      (real_sub
       (real_add (real_mul (c$1) (a$1)) (real_mul (c$2) (a$2)))
      (real_add (real_mul (c$1) (fbc$1)) (real_mul (c$2) (fbc$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      real_sub
      (real_sub
       (real_add (real_mul (c$1) (b$1)) (real_mul (c$2) (b$2)))
      (real_add (real_mul (c$1) (fac$1)) (real_mul (c$2) (fac$2))))
      (real_sub
       (real_add (real_mul (a$1) (b$1)) (real_mul (a$2) (b$2)))
      (real_add (real_mul (a$1) (fac$1)) (real_mul (a$2) (fac$2)))) =
      (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> (real_le (real_of_num 0) nradius /\
           real_sub
           (real_sub
            (real_add (real_mul (ncenter$1) (ncenter$1))
            (real_mul (ncenter$2) (ncenter$2)))
           (real_add
            (real_mul (ncenter$1)
            ((real_inv (real_of_num 2) % vector_add oc a)$1))
           (real_mul (ncenter$2)
           ((real_inv (real_of_num 2) % vector_add oc a)$2))))
           (real_sub
            (real_add
             (real_mul ((real_inv (real_of_num 2) % vector_add oc a)$1)
             (ncenter$1))
            (real_mul ((real_inv (real_of_num 2) % vector_add oc a)$2)
            (ncenter$2)))
           (real_add
            (real_mul ((real_inv (real_of_num 2) % vector_add oc a)$1)
            ((real_inv (real_of_num 2) % vector_add oc a)$1))
           (real_mul ((real_inv (real_of_num 2) % vector_add oc a)$2)
           ((real_inv (real_of_num 2) % vector_add oc a)$2)))) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           real_sub
           (real_sub
            (real_add (real_mul (ncenter$1) (ncenter$1))
            (real_mul (ncenter$2) (ncenter$2)))
           (real_add
            (real_mul (ncenter$1)
            ((real_inv (real_of_num 2) % vector_add oc b)$1))
           (real_mul (ncenter$2)
           ((real_inv (real_of_num 2) % vector_add oc b)$2))))
           (real_sub
            (real_add
             (real_mul ((real_inv (real_of_num 2) % vector_add oc b)$1)
             (ncenter$1))
            (real_mul ((real_inv (real_of_num 2) % vector_add oc b)$2)
            (ncenter$2)))
           (real_add
            (real_mul ((real_inv (real_of_num 2) % vector_add oc b)$1)
            ((real_inv (real_of_num 2) % vector_add oc b)$1))
           (real_mul ((real_inv (real_of_num 2) % vector_add oc b)$2)
           ((real_inv (real_of_num 2) % vector_add oc b)$2)))) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          real_sub
          (real_sub
           (real_add (real_mul (ncenter$1) (ncenter$1))
           (real_mul (ncenter$2) (ncenter$2)))
          (real_add
           (real_mul (ncenter$1)
           ((real_inv (real_of_num 2) % vector_add oc c)$1))
          (real_mul (ncenter$2)
          ((real_inv (real_of_num 2) % vector_add oc c)$2))))
          (real_sub
           (real_add
            (real_mul ((real_inv (real_of_num 2) % vector_add oc c)$1)
            (ncenter$1))
           (real_mul ((real_inv (real_of_num 2) % vector_add oc c)$2)
           (ncenter$2)))
          (real_add
           (real_mul ((real_inv (real_of_num 2) % vector_add oc c)$1)
           ((real_inv (real_of_num 2) % vector_add oc c)$1))
          (real_mul ((real_inv (real_of_num 2) % vector_add oc c)$2)
          ((real_inv (real_of_num 2) % vector_add oc c)$2)))) =
          real_pow nradius 2 [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [VECTOR_ADD_COMPONENT;
  VECTOR_SUB_COMPONENT;
  VECTOR_MUL_COMPONENT;
  VEC_COMPONENT]),6,5,4,8;
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add b c) dot
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add b c) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add c a) dot
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add c a) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add a b) dot
       vector_sub ncenter (real_inv (real_of_num 2) % vector_add a b) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      vector_sub a b dot vector_sub c fab = (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      vector_sub b c dot vector_sub a fbc = (real_of_num 0) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      vector_sub c a dot vector_sub b fac = (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> (real_le (real_of_num 0) nradius /\
           vector_sub ncenter
           (real_inv (real_of_num 2) % vector_add oc a) dot
           vector_sub ncenter
           (real_inv (real_of_num 2) % vector_add oc a) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           vector_sub ncenter
           (real_inv (real_of_num 2) % vector_add oc b) dot
           vector_sub ncenter
           (real_inv (real_of_num 2) % vector_add oc b) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          vector_sub ncenter
          (real_inv (real_of_num 2) % vector_add oc c) dot
          vector_sub ncenter
          (real_inv (real_of_num 2) % vector_add oc c) =
          real_pow nradius 2 [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [DOT_2; DOT_LSUB; DOT_RSUB]),6,5,4,9;
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (b,c)) dot
       vector_sub ncenter (midpoint (b,c)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (c,a)) dot
       vector_sub ncenter (midpoint (c,a)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (a,b)) dot
       vector_sub ncenter (midpoint (a,b)) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      vector_sub a b dot vector_sub c fab = (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      vector_sub b c dot vector_sub a fbc = (real_of_num 0) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      vector_sub c a dot vector_sub b fac = (real_of_num 0) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,a)) dot
           vector_sub ncenter (midpoint (oc,a)) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,b)) dot
           vector_sub ncenter (midpoint (oc,b)) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          vector_sub ncenter (midpoint (oc,c)) dot
          vector_sub ncenter (midpoint (oc,c)) =
          real_pow nradius 2 [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [midpoint]),6,5,4,10;
      ~(real_mul (real_sub (c$1) (a$1)) (real_sub (b$2) (a$2)) =
        real_mul (real_sub (b$1) (a$1)) (real_sub (c$2) (a$2))) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (b,c)) dot
       vector_sub ncenter (midpoint (b,c)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (c,a)) dot
       vector_sub ncenter (midpoint (c,a)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (a,b)) dot
       vector_sub ncenter (midpoint (a,b)) =
       real_pow nradius 2) /\
      real_mul (real_sub (fab$1) (a$1)) (real_sub (b$2) (a$2)) =
      real_mul (real_sub (b$1) (a$1)) (real_sub (fab$2) (a$2)) /\
      orthogonal (vector_sub a b) (vector_sub c fab) /\
      real_mul (real_sub (fbc$1) (b$1)) (real_sub (c$2) (b$2)) =
      real_mul (real_sub (c$1) (b$1)) (real_sub (fbc$2) (b$2)) /\
      orthogonal (vector_sub b c) (vector_sub a fbc) /\
      real_mul (real_sub (fac$1) (c$1)) (real_sub (a$2) (c$2)) =
      real_mul (real_sub (a$1) (c$1)) (real_sub (fac$2) (c$2)) /\
      orthogonal (vector_sub c a) (vector_sub b fac) /\
      real_mul (real_sub (fbc$1) (oc$1)) (real_sub (a$2) (oc$2)) =
      real_mul (real_sub (a$1) (oc$1)) (real_sub (fbc$2) (oc$2)) /\
      real_mul (real_sub (fac$1) (oc$1)) (real_sub (b$2) (oc$2)) =
      real_mul (real_sub (b$1) (oc$1)) (real_sub (fac$2) (oc$2)) /\
      real_mul (real_sub (fab$1) (oc$1)) (real_sub (c$2) (oc$2)) =
      real_mul (real_sub (c$1) (oc$1)) (real_sub (fab$2) (oc$2))
      ==> (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,a)) dot
           vector_sub ncenter (midpoint (oc,a)) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,b)) dot
           vector_sub ncenter (midpoint (oc,b)) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          vector_sub ncenter (midpoint (oc,c)) dot
          vector_sub ncenter (midpoint (oc,c)) =
          real_pow nradius 2 [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [orthogonal; dist; NORM_POW_2]),6,5,4,11;
      ~collinear {a, b, c} /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (b,c)) dot
       vector_sub ncenter (midpoint (b,c)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (c,a)) dot
       vector_sub ncenter (midpoint (c,a)) =
       real_pow nradius 2) /\
      (real_le (real_of_num 0) nradius /\
       vector_sub ncenter (midpoint (a,b)) dot
       vector_sub ncenter (midpoint (a,b)) =
       real_pow nradius 2) /\
      collinear {a, b, fab} /\
      orthogonal (vector_sub a b) (vector_sub c fab) /\
      collinear {b, c, fbc} /\
      orthogonal (vector_sub b c) (vector_sub a fbc) /\
      collinear {c, a, fac} /\
      orthogonal (vector_sub c a) (vector_sub b fac) /\
      collinear {oc, a, fbc} /\
      collinear {oc, b, fac} /\
      collinear {oc, c, fab}
      ==> (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,a)) dot
           vector_sub ncenter (midpoint (oc,a)) =
           real_pow nradius 2) /\
          (real_le (real_of_num 0) nradius /\
           vector_sub ncenter (midpoint (oc,b)) dot
           vector_sub ncenter (midpoint (oc,b)) =
           real_pow nradius 2) /\
          real_le (real_of_num 0) nradius /\
          vector_sub ncenter (midpoint (oc,c)) dot
          vector_sub ncenter (midpoint (oc,c)) =
          real_pow nradius 2 [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COLLINEAR_3_2D]),6,5,4,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [dist; NORM_EQ_SQUARE; REAL_POS]),6,5,4,13;
    midpoint (a,b) = mab /\
    midpoint (b,c) = mbc /\
    midpoint (c,a) = mac /\
    ~collinear {a, b, c} /\
    distance (ncenter,mbc) = nradius /\
    distance (ncenter,mac) = nradius /\
    distance (ncenter,mab) = nradius /\
    collinear {a, b, fab} /\
    orthogonal (vector_sub a b) (vector_sub c fab) /\
    collinear {b, c, fbc} /\
    orthogonal (vector_sub b c) (vector_sub a fbc) /\
    collinear {c, a, fac} /\
    orthogonal (vector_sub c a) (vector_sub b fac) /\
    collinear {oc, a, fbc} /\
    collinear {oc, b, fac} /\
    collinear {oc, c, fab}
    ==> distance (ncenter,midpoint (oc,a)) = nradius /\
    distance (ncenter,midpoint (oc,b)) = nradius /\
    distance (ncenter,midpoint (oc,c)) = nradius [14]
      by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SYM) MP_TAC))),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term "a /\\ b /\\ c /\\ d /\\ e <=> b /\\ c /\\ d /\\ a /\\ e")]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;
